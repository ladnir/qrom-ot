import EchoOT.BatchOT.Global.AuthHonestExecution
import EchoOT.BatchOT.Global.PassiveStockFlat

/-! # Classical schedule exported by the native honest simulator -/

noncomputable section

namespace EchoOT.BatchOT.Global.AuthenticatedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Rows
open ReceiverRuntime (Schedule)
open ReceiverPhysicalTrigger (Size)
open PassiveRuntime (Memory)
open AuthenticatedForward (SetupState)
open AuthenticatedLayout (unpack)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Native honest delivery executes the classical passive schedule against the
original OT state. The transcript preparation uses the current target table. -/
theorem closedSchedule_flat {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ)
    (e : Empty ↪ W) (q : Schedule P) (m : Memory H) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (stock sid encS H k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend ρ (Size P Sid)) =
      (PassiveFlat.classical q (PassiveFlat.prepare H (unpack g.lookup sid) m) ot).eval.map
        (fun (v,a,f) => (Sum.inr v,((Memory.active a,f),g),zeroExtend ρ (Size P Sid))) := by
  rw [closedSchedule]
  change (ProbOracleComp.runWith (PassiveRuntime.algebraic sid {tables := unpack g.lookup})
    (PassiveRuntime.step H q m) ot).map _ = _
  rw [PassiveFlat.evalStep, PMF.map_comp]
  rfl

end EchoOT.BatchOT.Global.AuthenticatedHonest
