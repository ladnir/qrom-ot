import EchoOT.BatchOT.Global.PassiveRuntime
import EchoOT.BatchOT.Global.AuthenticatedReceiver

/-! # Passive simulator for four-round OT on the shared setup

The simulator generates a private first flight and encrypted packet. It
reads the public challenge addressed by their digests. Only the ideal OT's
status and delivery port are needed after the simulated response.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedHonest
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting ReceiverBasisRead
open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Receiver.Rows GlobalLayout
open ReceiverRuntime (Reg Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

open PassiveRuntime (Actions Memory step)

variable [Nonempty P.Table] [Nonempty P.Seed]

open AuthenticatedLayout AuthenticatedReceiver
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)

def physical (sid : Sid) (C : Finset (Fin 2)) :
    (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) →
      AuthenticatedForward.Run P sid C (Actions P q)
  | .inl ⟨h,x⟩ =>
    let e : Reg P Sid ↪ ReceiverRuntime.W P Sid := Function.Embedding.inl
    nativeWord (Sid := Sid) h <$> readWord e (encode sid h x)
      (fun op => ProbOracleComp.query (spec := AuthenticatedForward.Ports P sid C) (.inl op))
      (ProbOracleComp.query (spec := AuthenticatedForward.Ports P sid C)
        (.inr ⟨.inr (⟨.adversary, trivial⟩, .eval), e⟩))
  | .inr b => do
    let r ← ProbOracleComp.query (spec := AuthenticatedForward.Ports P sid C)
      (.inr ⟨.inl (.inr (.inl b)),(Function.Embedding.ofIsEmpty : Empty ↪ ReceiverRuntime.W P Sid)⟩)
    return match r with | .inr (.inl out) => out | _ => .ack

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Simulate the visible honest schedule using public hash reads and the
ideal functionality's readiness and delivery commands. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg _ := ReceiverReal.Reg P Sid
  machine _ C := {
    State := Memory H
    init := Memory.fresh <$> passiveCoins encS H
    handle
      | .inl _ => fun s => pure (.inl none,s)
      | .inr q => fun s =>
        (fun (r,s') => (.inr r,s')) <$> ProbOracleComp.simulate (physical sid C) (step H q s) }

open AuthenticatedAbsorb
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)

abbrev Caller (P : Params) (sid : Sid) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
    (fun k => Inside (outside (held sid 2) Position.party ∅) (SetupL P Sid k))
    (Inside (outside (held sid 2) Position.party ∅) (SetupR P)) (ReceiverReal.PL P) LA

/-- Both honest-case endpoints retain the same linked, scoped caller and its
native direct access to foreign sessions throughout delivery. -/
theorem paired_exec {AQ AR : Type} {LA : ℕ → AQ → Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (A : RealAdv P sid AQ AR LA) (Z : Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) :
    (Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
        A ∅ Z k z,
     Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
        (compSim A (simulator sid encS H)) ∅ Z k z) =
    (Quantum.GlobalPort.exec (routedSetup sid) (AuthenticatedReal.protocol sid encS keyS)
        (relay P sid) ∅ (scopedJoint A ∅ Z) k z,
     Quantum.GlobalPort.exec (routedSetup sid) (AuthenticatedForward.protocol sid)
        (simulator sid encS H) ∅ (scopedJoint A ∅ Z) k z) := by
  apply Prod.ext
  · exact (AuthenticatedReal.real_exec_eq sid encS keyS A ∅ Z k z).symm.trans
      (exec_eq_dummy _ _ A ∅ Z k z)
  · exact (AuthenticatedLayout.exec_eq sid (AuthenticatedForward.protocol sid)
      (compSim A (simulator sid encS H)) ∅ Z k z).symm.trans
      (exec_compSim A (simulator sid encS H) _ _ ∅ Z k z)

end EchoOT.BatchOT.Global.AuthenticatedHonest
