import EchoOT.BatchOT.Global.M6SimQPTInitAssemble

/-! # Transport receiver offset approximation to the selected native machine -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue M6Profile
open scoped ENNReal

private theorem map_init_cast {O J K : Type} {L I : J → Type} {LL II : K → Type}
    (M N : QMachine O L I LL II) (h : M = N) :
    N.init.eval.map (cast (congrArg QMachine.State h).symm) = M.init.eval := by
  subst N
  change M.init.eval.map id = M.init.eval
  exact PMF.map_id _

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid)

theorem receiverMachine_eq (k j : ℕ) :
    (M6Profile.controller I sid k).machine j {1} =
      M6SimLowerController.machine ((AuthenticatedReceiver.core sid (I.enc k)).machine j {1}) := by
  have hn : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hs : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp only [M6Profile.controller, M6SimLowerController.controller, M6SimBudget.controller, hn, hs,
    ite_false, ite_true]

/-- The controller with a replacement for the receiver's two offset tapes.
The other branches are convenient exact defaults for this replacement lemma. -/
def withReceiverOffsets (d : ∀ k, ProbComp (F k).Offset) (k j : ℕ) (C : Finset (Fin 2)) :
    ProbComp ((M6Profile.controller I sid k).machine j C).State :=
  if hc : C = {1} then
    cast ((congrArg (fun Z => ((M6Profile.controller I sid k).machine j Z).State) hc).trans
      (congrArg QMachine.State (receiverMachine_eq I sid k j))).symm <$>
      receiverDrawPacked (ProbComp.uniform _) (ProbComp.uniform _) (d k)
        (samplePi (I.enc k)) (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)
  else ((M6Profile.controller I sid k).machine j C).init

theorem withReceiverOffsets_close (d : ∀ k, ProbComp (F k).Offset)
    (ε : ℕ → ℝ≥0∞) (hd : ∀ k, CloseTo (ProbComp.uniform (F k).Offset).eval (d k).eval (ε k))
    (k : ℕ) (C : Finset (Fin 2)) :
    CloseTo ((M6Profile.controller I sid k).machine k C).init.eval
      (withReceiverOffsets I sid d k k C).eval (ε k + ε k) := by
  by_cases hc : C = {1}
  · subst C
    have h := (receiver_offset_close sid (I.enc k) k (d k) (ε k) (hd k)).map
      (cast (congrArg QMachine.State (receiverMachine_eq I sid k k)).symm)
    rw [← eval_receiverDrawPacked] at h
    rw [show ((AuthenticatedReceiver.core sid (I.enc k)).machine k {1}).init =
        (M6SimLowerController.machine ((AuthenticatedReceiver.core sid (I.enc k)).machine k {1})).init
        from rfl, map_init_cast _ _ (receiverMachine_eq I sid k k)] at h
    simpa only [withReceiverOffsets, dite_true, ProbComp.eval_map] using h
  · simp only [withReceiverOffsets, hc, dite_false]
    exact (CloseTo.refl _).mono zero_le

end EchoOT.BatchOT.Global.M6SimQPT
