import QromOT.Efficiency.Simulator.SparseSchedule
import QromOT.Efficiency.Simulator.ReadOrder
import QromOT.Efficiency.Simulator.InitClose

/-! # Sparse controller schedule through actual elementary authenticated routing -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile BasisGates CertifiedSimLower

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid)

def stampedRuntime {P : Params} (sid : Sid) (C : Finset (Fin 2)) {α : Type}
    (prog : ReceiverRuntime.Runtime P Sid α) :
    ProbOracleComp (QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid)) α :=
  ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid C))
    (ProbOracleComp.simulate (AuthenticatedForward.redirect sid C) prog)

omit [∀ k, Nonempty (F k).OutSeed] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] in
abbrev receiverScoped (k : ℕ) : AuthenticatedReceiver.IdealAdv (F k) sid (AuthenticatedReceiver.Control (F k))
    (AuthenticatedReceiver.Return (F k)) (AuthenticatedReceiver.Lend (F k)) where
  Reg _ := ReceiverRuntime.Reg (F k) Sid
  machine j C := CertifiedSimLowerController.machine ((AuthenticatedReceiver.core sid (I.enc k)).machine j C)

omit [∀ k, Nonempty (F k).OutSeed] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] in
/-- The lowered, stamped receiver machine uses the sparse schedule on every
activation, including typed malformed messages, idle delivery and reads. -/
theorem stamped_receiver_schedule (k : ℕ) (q : ReceiverRuntime.Schedule (F k))
    (s : ReceiverRuntime.Memory (F k)) :
    (((Quantum.GlobalPort.routeAccess
      (receiverScoped I sid k)) k {1}).handle (.inr q)).run s =
      (fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (replace load)
        (stampedRuntime sid {1} (sourceSchedule sid (I.enc k) q s)) := by
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _
    ((fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1})
      (ReceiverRuntime.step sid (I.enc k) q s))) = _
  rw [receiver_schedule_source, ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, stamp_replace]
  rfl

theorem receiver_routed_eq (k : ℕ) :
    (Quantum.GlobalPort.routeAccess (CertifiedProfile.controller I sid k)) k {1} =
      (Quantum.GlobalPort.routeAccess (receiverScoped I sid k)) k {1} := by
  unfold Quantum.GlobalPort.routeAccess
  dsimp only
  have h := receiverMachine_eq I sid k k
  change (CertifiedProfile.controller I sid k).machine k {1} = (receiverScoped I sid k).machine k {1} at h
  cases h
  rfl

private theorem handle_cast {W J K : Type} {L R : J → Type} {LL RR : K → Type}
    (M N : QMachine W L R LL RR) (h : M = N) (q : K) (s : N.State) :
    (M.handle q).run (cast (congrArg QMachine.State h).symm s) =
      (fun x => (x.1,cast (congrArg QMachine.State h).symm x.2)) <$> (N.handle q).run s := by
  subst M
  exact (id_map _).symm

/-- Changing the initializer leaves the exact stamped sparse schedule in place. -/
theorem sampled_receiver_schedule (draw : Samplers I sid) (k : ℕ)
    (q : ReceiverRuntime.Schedule (F k)) (s : ReceiverRuntime.Memory (F k)) :
    ((((machine I sid draw k {1}).handle (.inr q)).run
      (cast (congrArg QMachine.State (receiver_routed_eq I sid k)).symm s))) =
      (fun x => (Sum.inr x.1,cast (congrArg QMachine.State (receiver_routed_eq I sid k)).symm x.2)) <$>
        ProbOracleComp.simulate (replace load) (stampedRuntime sid {1} (sourceSchedule sid (I.enc k) q s)) := by
  change (((Quantum.GlobalPort.routeAccess (CertifiedProfile.controller I sid k)) k {1}).handle (.inr q)).run _ = _
  rw [handle_cast _ _ (receiver_routed_eq I sid k), stamped_receiver_schedule, Functor.map_map]

end QromOT.BatchOT.Global.SimQPT
