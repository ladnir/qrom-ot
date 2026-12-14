import QromOT.Efficiency.Simulator.Explicit.ReceiverActivation

/-! # Exact raw-word machines for the sender and passive schedules -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile BasisGates CertifiedSimLower
open SimQPT (stamp_replace)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid) (d : ∀ k, Defaults (F k))

abbrev explicitSenderScoped (k : ℕ) :=
  CertifiedSimLowerExec.lowerScoped (senderCore sid (I.key k) (I.cfg k) (d k))

abbrev explicitPassiveScoped (k : ℕ) :=
  CertifiedSimLowerExec.lowerScoped (passiveCore sid (I.enc k) (I.hide k) (d k))

theorem explicit_sender_routed (k : ℕ) :
    (Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k {0} =
      (Quantum.GlobalPort.routeAccess (explicitSenderScoped I sid d k)) k {0} := by
  simp only [explicitController,controller,CertifiedSimLowerExec.lowerScoped,rawController,
    explicitSenderScoped,Quantum.GlobalPort.routeAccess]
  rfl

theorem explicit_passive_routed (k : ℕ) :
    (Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k ∅ =
      (Quantum.GlobalPort.routeAccess (explicitPassiveScoped I sid d k)) k ∅ := by
  simp only [explicitController,controller,CertifiedSimLowerExec.lowerScoped,rawController,
    explicitPassiveScoped,Quantum.GlobalPort.routeAccess]
  rfl

omit [DecidableEq Sid] [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] in
theorem explicit_sender_stamp (k : ℕ) (q : ReceiverRuntime.Schedule (F k))
    (s : SenderRuntime.Memory (F k)) :
    (((Quantum.GlobalPort.routeAccess (explicitSenderScoped I sid d k)) k {0}).handle (.inr q)).run s =
      (fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (replace load)
        (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0})) <|
          ProbOracleComp.simulate (AuthSender.redirect sid {0}) (senderSchedule (d k) sid (I.cfg k) q s)) := by
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _
    ((fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (AuthSender.redirect sid {0})
      (senderSchedule (d k) sid (I.cfg k) q s))) = _
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, stamp_replace]

omit [DecidableEq Sid] in
theorem explicit_passive_stamp (k : ℕ) (q : ReceiverRuntime.Schedule (F k))
    (s : PassiveRuntime.Memory (I.hide k)) :
    (((Quantum.GlobalPort.routeAccess (explicitPassiveScoped I sid d k)) k ∅).handle (.inr q)).run s =
      (fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (replace load)
        (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid ∅)) <|
          ProbOracleComp.simulate (AuthenticatedHonest.physical sid ∅) (passiveSchedule (d k) (I.hide k) q s)) := by
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _
    ((fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (AuthenticatedHonest.physical sid ∅)
      (passiveSchedule (d k) (I.hide k) q s))) = _
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, stamp_replace]

end QromOT.BatchOT.Global.SimQPTExplicit
