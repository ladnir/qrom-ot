import QromOT.Grouped.Suffix
import QromOT.Algebra.Average
import QromOT.Grouped.FSAdaptive

/-! # From adaptive packet selection to the statistical sender bound

The stopping observation records every value needed to resume the
computation. Only its body marginal is used for the sparse search bound.
The continuation can depend on that entire observation and table.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Finset FS General.Realization.AsymFS
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open Cslib.Probability Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 800000

theorem mix_dist {A B : Type} [Fintype A] [Fintype B]
    (p : PMF A) (f g : A → PMF B) :
    dist (p.bind f) (p.bind g) ≤ ∑ a, (p a).toReal * dist (f a) (g a) := by
  rw [← dist_bind_pair]
  refine le_trans (le_of_eq ?_) (dist_map_le _ _ Prod.snd)
  simp only [PMF.map_bind,PMF.map_comp, show ∀ a : A, Prod.snd ∘ Prod.mk a = (id : B → B) from fun _ => rfl,PMF.map_id]

theorem mix_mean {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (f g : A → PMF B) :
    dist ((𝒰 A).bind f) ((𝒰 A).bind g) ≤ 𝔼 a, dist (f a) (g a) := by
  refine (mix_dist _ _ _).trans (le_of_eq ?_)
  simp [uniformOfFintype_apply,← mul_sum, Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

variable {P : Params} {S : Shape P} {d : ℕ} {Ω : Type} [Fintype Ω]
  [Nonempty (S.G → S.A)] [Nonempty P.OutSeed]

/-- A missing response means the check is never reached. -/
def resume (ideal : Bool) (T : S.Table) (k : S.First) (K : S.G → S.A → P.KeyCoins)
    (r : S.Receiver) (stop : Ω → Option (S.Response × P.Choice))
    (post : Ω → Option (Last P) → PMF Bool) (ω : Ω) : PMF Bool :=
  match stop ω with
  | none => post ω none
  | some (R,σ) =>
    ((𝒰 (S.G → S.A)).bind
      (if ideal then suffixIdeal T k R K r σ else suffixReal T k R K r σ)).bind (post ω)

variable (M : OutputSpec P d) (T : S.Table) (k : S.First) (K : S.G → S.A → P.KeyCoins)
  (r : S.Receiver) (stop : Ω → Option (S.Response × P.Choice))
  (post : Ω → Option (Last P) → PMF Bool)

def bodyOf (stop : Ω → Option (S.Response × P.Choice)) (ω : Ω) :=
  (stop ω).map fun x => x.1.1

def risk (T : S.Table) (k : S.First) (K : S.G → S.A → P.KeyCoins) (x : Option S.Body) :=
  (x.map fun i => if badPacket T K k i then (1:ℝ) else 0).getD 0

omit [Fintype Ω] in
include M in
theorem resume_bound (ω : Ω) :
    dist (resume false T k K r stop post ω) (resume true T k K r stop post ω) ≤
      risk T k K (bodyOf stop ω) + suffixLoss S d := by
  unfold resume bodyOf risk
  cases h : stop ω with
  | none => simpa only [dist_self, Option.map_none,Option.getD_none,zero_add] using
      (suffix_nonneg (S := S) (d := d))
  | some p =>
    obtain ⟨R,σ⟩ := p
    simp only [Option.map_some,Option.getD_some, Bool.false_eq_true,↓reduceIte]
    split
    · exact (dist_le_one _ _).trans (le_add_of_nonneg_right suffix_nonneg)
    · rename_i good
      rw [zero_add]
      exact (dist_bind_le _ _ _).trans (suffix_bound M T k R K r σ good)

include M in
theorem mix_bound (p : PMF Ω) :
    dist (p.bind (resume false T k K r stop post)) (p.bind (resume true T k K r stop post)) ≤
      average (p.map (bodyOf stop)) (risk T k K) + suffixLoss S d := by
  rw [average_map]
  refine (mix_dist _ _ _).trans ?_
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (resume_bound M T k K r stop post a) ENNReal.toReal_nonneg).trans ?_
  simp only [average,mul_add,sum_add_distrib,← sum_mul,sum_toReal,one_mul,le_refl]

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Seed] [Nonempty (CheckSlice P)] [Nonempty S.Table]

include M in
/-- Adaptive selection of the packet, arbitrary resumption with the complete
classical outcome, and the ideal or real correction and payload rules. -/
theorem adaptive_suffix {sec Q : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P))
    (z : S.Masks) (p : S.Table → S.Bank)
    (Y : S.Table → ProbOracleComp (ClosedPorts V) (Option S.Body))
    (s : DeviceState (Wires.card V) Ref Unit)
    (locality : ∀ T t F, TableLocal (Val := fun _ : S.Body => Dig P) Ref Q
      (fun H => Y (fsWrite T (t,F,H))))
    (draw : S.Table → PMF Ω) (hdraw : ∀ T, (draw T).map (bodyOf stop) =
      (ProbOracleComp.runWith (closedHandler V) (Y T) s).map Prod.fst)
    (next : S.Table → Ω → Option (Last P) → PMF Bool) :
    let play := fun mode => (𝒰 S.Table).bind fun U => (draw U).bind
      (resume mode (put k z U (p U)) k K r stop (next U))
    dist (play false) (play true) ≤
      ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d := by
  dsimp only
  refine (mix_mean _ _).trans ?_
  refine le_trans (expect_le_expect fun U _ => mix_bound M (put k z U (p U)) k K r
    stop (next U) (draw U)) ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine add_le_add_left ?_ _
  refine le_trans (le_of_eq ?_) (adaptive b hrate K k z p Y s locality)
  refine expect_congr rfl fun U _ => ?_
  rw [hdraw]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end QromOT.BatchOT.Grouped.Shape
