import QromOT.Grouped.EightObserveBody
import QromOT.Grouped.EightFSAdaptive

/-! # Adaptive sender verification with all earlier queries counted -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
open General.Realization.AsymFS
open Finset Cslib.Probability.PMF KeyGame SenderGame
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Book) (k : S.KeysMsg) (z : S.Masks) (K : SenderGame.Secrets S)
  (g : GlobalState S Sid)



variable {d : ℕ} (M : OutputSpec S d)
theorem bool_event (p q : PMF Bool) :
    |(p true).toReal - (q true).toReal| ≤ dist p q := by
  have h := sum_toReal p
  have h' := sum_toReal q
  rw [Fintype.sum_bool] at h h'
  rw [dist_eq,Fintype.sum_bool,show (p false).toReal - (q false).toReal =
    -((p true).toReal - (q true).toReal) by linarith,abs_neg]
  linarith


include M in
theorem verify_bound {sec Q : ℕ}
    (b : CountBudget sec (Fintype.card Challenge) (Fintype.card Digest) (Fintype.card (Pattern S)))
    (hrate : ∀ v : Pattern S, b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice S))
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (B : Base S Sid) :
    dist ((𝒰 S.Book).bind fun U => prior E sid Y ρ U k z K B)
      ((𝒰 S.Book).bind fun U => postCheck E sid Y ρ U k z K B false) ≤
        ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d := by
  let g := ambient sid B
  refine (Shape.mix_mean _ _).trans ?_
  refine le_trans (expect_le_expect fun U _ =>
    switch_mass E sid (patched U k z K) k Y g ρ K
      (actualRules (patched U k z K) k z K) (idealRules (patched U k z K) k z K)
      (pointwise M _ k K z)) ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine add_le_add_left ?_ _
  refine le_trans (le_of_eq ?_) (adaptive b hrate K k z (fun U => prescribe k z (publicAt U K))
    (fun U => monitor E sid (patched U k z K) k Y g {}) ρ
    (fun U t F => monitor_local E sid U k Y g Ref z K t F hq))
  refine expect_congr rfl fun U _ => ?_
  rw [mark_law]
  exact sum_congr rfl fun _ _ => mul_comm _ _
variable [Fintype Sid] [Fintype S.SK] (key : ProbComp S.SK)
include M in
theorem trial_check {sec Q : ℕ}
    (b : CountBudget sec (Fintype.card Challenge) (Fintype.card (Digest)) (Fintype.card (Pattern S)))
    (hrate : ∀ v : (Pattern S), b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice S)) (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(priorTrial E sid Y ρ key true).toReal -
      (postTrial E sid Y ρ key false true).toReal| ≤
        ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d := by
  unfold priorTrial postTrial trial
  refine common _ fun B => ?_
  conv => lhs; arg 1; lhs; rw [PMF.bind_comm]
  conv => lhs; arg 1; rhs; rw [PMF.bind_comm]
  refine common _ fun y => ?_
  conv => lhs; arg 1; lhs; rw [bind_comm_two]
  conv => lhs; arg 1; rhs; rw [bind_comm_two]
  refine common _ fun a => common _ fun m => ?_
  have h := verify_bound E sid Y ρ a m (Function.curry y) M b hrate hq B
  exact (bool_event _ _).trans h

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
