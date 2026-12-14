import EchoOT.BatchOT.Global.ReceiverDenseRun
import EchoOT.BatchOT.Global.ReceiverIdealSchedule

/-! # Scheduling correspondence under the four-port adapter -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EchoOT.BatchOT.Global.ReceiverLocalSchedule
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FixedTables

variable {P : Params} {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Seed]

theorem schedule_match (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P) :
    ReceiverDenseRun.ScheduleMatch (V := V) (Ref := Ref) encS κ T := by
  rintro q e ⟨u,d⟩ hu
  cases q with
  | deliver i =>
    refine Eq.trans ?_ (ReceiverIdealSchedule.closed_schedule encS T κ (.deliver i) e u
      (zeroExtend d (Wires.card ReceiverDenseHost.Reg)) hu).symm
    change ((ReceiverIdeal.classical encS T (.deliver i) u).map _).map _ = _
    rw [PMF.map_comp]
    rfl
  | read i =>
    refine Eq.trans ?_ (ReceiverIdealSchedule.closed_schedule encS T κ (.read i) e u
      (zeroExtend d (Wires.card ReceiverDenseHost.Reg)) hu).symm
    change ((ReceiverIdeal.classical encS T (.read i) u).map _).map _ = _
    rw [PMF.map_comp]
    rfl
  | inject i x =>
    refine Eq.trans ?_ (ReceiverIdealSchedule.closed_schedule encS T κ (.inject i x) e u
      (zeroExtend d (Wires.card ReceiverDenseHost.Reg)) hu).symm
    change ((ReceiverIdeal.classical encS T (.inject i x) u).map _).map _ = _
    rw [PMF.map_comp]
    rfl

end EchoOT.BatchOT.Global.ReceiverLocalSchedule
