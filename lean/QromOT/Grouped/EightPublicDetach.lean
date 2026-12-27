import QromOT.Grouped.EightPublicPad
import QromOT.Grouped.EightReceiverBound
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
open Transcript.MaskGame.Stop
open QromOT.BatchOT.Grouped.Eight.Ring
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)

variable (a : Odd S)
def mu (S : Suite) := pi (α := fun _ : S.G => Coins) (fun _ => coins)

def see (d : Shifts) (c : S.G → Coins) : Public S := (d,fun i => (sample T k d i (c i)).1)
def seeds (d : Shifts) (c : S.G → Coins) (j : S.G × Digit) :=
  (sample T k d j.1 (c j.1)).2 j.2

def attached := 𝔼 d, average (mu S) fun c =>
  𝔼 t : Tables S, value sid E Y ρ B (withPads T s d t)
    (story T s k u f a (see T k d c) (FreshPad.read (seeds T k d c) t))

def detached := 𝔼 d, average (mu S) fun c =>
  𝔼 t : Tables S, 𝔼 v : Pads S, value sid E Y ρ B (withPads T s d t)
    (story T s k u f a (see T k d c) v)

theorem detach {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |attached sid E Y ρ B T s k u f a - detached sid E Y ρ B T s k u f a| ≤
      charge T k + Q * 2 / √(Fintype.card Seed) := by
  have h := GroupLaw.detach (𝒰 Shifts) (law T k) (dec E sid s.ξ) (enc E s.ξ)
    (fun _ => relabelState (Equiv.sumEmpty W Empty).symm ρ) (routed sid E Y B T s k u f a)
    (fun _ _ => route_cost E _ _ _ _ _ hq)
  have pe (d : Shifts) : pi (α := fun _ : S.G => Info × (Digit → Seed)) (law T k d) =
      (mu S).map (fun r i => sample T k d i (r i)) :=
    pi_map (α := fun _ : S.G => Coins) (β := fun _ => Info × (Digit → Seed))
      (fun _ => coins) (sample T k d)
  simp only [GroupLaw.batch,GroupLaw.collect,pe,MarginalCoupling.reveal,average_map,
    average_bind,average_uniform,FreshPad.Coins,expect_prod,routed_eq,expect_const univ_nonempty] at h
  simp only [charge,average_uniform]
  unfold attached detached see seeds
  rw [Subsingleton.elim (fun a b : S.G => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq S.G)] at h
  rw [Subsingleton.elim (fun a b : Digit => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq Digit)] at h
  rw [Subsingleton.elim (fun a b : Seed => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq Seed)] at h
  exact h

theorem mean_le {X : Type} [Fintype X] (q : PMF X) {f g : X → ℝ} {c : ℝ}
    (h : ∀ x, |f x - g x| ≤ c) : |average q f - average q g| ≤ c := by
  unfold average
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ x, (q x).toReal * c) (sum_le_sum fun x _ => ?_) ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg
  · rw [← sum_mul,sum_toReal,one_mul]

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
