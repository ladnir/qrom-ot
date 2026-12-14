import EchoOT.BatchOT.Global.M6SimQPTExplicitPassivePure
import EchoOT.BatchOT.Global.AuthHonestNativeReplay

/-! # Initialized native execution of the explicit passive simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
open AuthReceiverReplayCaller CorruptSender Receiver.Rows

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty {Δ : P.L // P.π Δ = 1}]

theorem passive_stock_step (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ) (q : ReceiverRuntime.Schedule P) (e : Empty ↪ W)
    (m : PassiveRuntime.Memory H) (ot : BatchState P) (g : Bank P Sid)
    (z : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (passiveStock sid encS H d k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (ReceiverPhysicalTrigger.Size P Sid)) =
      QMachine.closedCall (AuthenticatedHonest.stock sid encS H k) W Ref
        (.inr ⟨.inl (.inr (.inr q)),e⟩) (((m,ot),g),zeroExtend z (ReceiverPhysicalTrigger.Size P Sid)) := by
  rw [passive_stock_eval d, AuthenticatedHonest.closedSchedule sid encS H k e q m ot g z]
  rw [passive_runCode, passive_schedule_eval, PMF.map_comp]
  rfl
abbrev PassiveLocal (H : RowHiding P) (Sid : Type) := (PassiveRuntime.Memory H × BatchState P) × Bank P Sid

theorem passive_setup (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ) : SetupLaws (passiveStock sid encS H d k)
      (id : PassiveLocal H Sid → _) (fun _ => True) := by
  let adv := Quantum.GlobalPort.routeAccess (passiveCore sid encS H d)
  refine ⟨?_,?_,fun _ _ _ _ _ => trivial⟩
  · intro c u g _
    have h := AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol sid) adv k ∅ c u g
    rw [← answer_lookup] at h
    exact h
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol sid) adv k ∅ c w u g

theorem passive_setup_old (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ) :
    SetupLaws (AuthenticatedHonest.stock sid encS H k) (id : PassiveLocal H Sid → _) (fun _ => True) := by
  let adv := Quantum.GlobalPort.routeAccess (AuthenticatedHonest.simulator sid encS H)
  refine ⟨?_,?_,fun _ _ _ _ _ => trivial⟩
  · intro c u g _
    have h := AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol sid) adv k ∅ c u g
    rw [← answer_lookup] at h
    exact h
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol sid) adv k ∅ c w u g

set_option maxHeartbeats 250000 in
theorem passive_classical (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ) :
    ClassicalLaw (W := W) (Ref := Ref) (passiveStock sid encS H d k) (id : PassiveLocal H Sid → _)
      (AuthenticatedHonest.nativeStep sid H) (fun _ => True) := by
  intro j e u g ρ _
  rcases u with ⟨m,ot⟩
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, passive_handle_party_explicit, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [AuthenticatedHonest.nativeStep, PMF.pure_map, placeState, id_eq]
  · erw [QMachine.closedCall_inr, passive_handle_routed_explicit, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [AuthenticatedHonest.nativeStep, PMF.pure_map, placeState, id_eq]
  · simp only [AuthenticatedHonest.nativeStep, PMF.map_comp]
    exact (passive_stock_step d sid encS H k q e m ot g ρ).trans
      (AuthenticatedHonest.closedSchedule_flat sid encS H k e q m ot g ρ)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
