import QromOT.Grouped.ScheduledWrite
import QromOT.Grouped.VerifyBound

/-! # Averaging the programming loss without a factor for the number of cells -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Table) (k : S.First) (z : S.Masks) (K : S.G → S.A → P.KeyCoins)
  (g : GlobalState S Sid)


theorem mean_draw {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((𝒰 α).bind f) true).toReal = 𝔼 x, (f x true).toReal := by
  rw [bind_apply_toReal]
  exact average_uniform _

theorem common {α : Type} [Fintype α] (p : PMF α) {f h : α → PMF Bool} {δ : ℝ}
    (hb : ∀ a, |(f a true).toReal - (h a true).toReal| ≤ δ) :
    |(p.bind f true).toReal - (p.bind h true).toReal| ≤ δ := by
  exact (bind_gap _ _ _ (fun _ => δ) hb).trans (average_const _ _).le

def once (delayed : Bool) (f : Rule S) :=
  let U := patched T k z K
  let v := if delayed then scene T U else fun _ => U
  closed (E.compile sid v (step k f) Y (.inl {}) g) ρ

variable [Nonempty S.D] (D : Translation S) (f : S.First → S.Masks → Rule S)
  {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def drawn (delayed : Bool) :=
  (𝒰 S.First).bind fun a => (𝒰 S.Masks).bind fun b =>
    once E sid Y ρ T a b K g delayed (f a b)

include D hq in
theorem write_loss :
    |(drawn E sid Y ρ T K g f false true).toReal -
      (drawn E sid Y ρ T K g f true true).toReal| ≤ Q * 2 / √(Fintype.card P.Pad) := by
  simp only [drawn,mean_draw]
  rw [D.average,D.average (fun k z => (once E sid Y ρ T k z K g true (f k z) true).toReal)]
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ => ?_)
  let ks := fun n => D.packet n a
  let zs := fun n => Translation.masks S n b
  let all := fun n => patched T (ks n) (zs n) K
  have h := scheduled E sid T all ks (fun n => f (ks n) (zs n))
    (D.marks a b) (D.disjoint a b) (D.off a b T (publicKeys T K)) Y g Ref hq (.inl {})
  have v := h.abs_mean_le (by norm_num) {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton, sub_div, ← Fintype.expect_eq_sum_div_card] at v
  exact v

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
