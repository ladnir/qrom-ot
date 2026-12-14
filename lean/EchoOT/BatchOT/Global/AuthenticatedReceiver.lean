import EchoOT.BatchOT.Global.AuthenticatedTables
import EchoOT.BatchOT.Global.AuthenticatedReal
import EchoOT.BatchOT.Global.AuthenticatedForwardHost
import EchoOT.BatchOT.Global.AuthenticatedForwardCost
import EchoOT.BatchOT.Global.AuthenticatedAbsorbSimulator
import EchoOT.BatchOT.Global.AuthenticatedAbsorbDummy

/-! # Native endpoints for the corrupt-receiver comparison

One simulator is fixed from the real adversary. Both executions reduce exactly
to the same scoped caller. The outside caller retains its full authenticated
setup interface, including adaptive writes on other sessions.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] {LA : ℕ → AQ → Type}

abbrev RealAdv (P : Params) (s : Sid) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held s 2) Position.party (BatchInput P) (OTOutput P.Output)
    (Schedule P) (Option (FS.Message P)) AQ AR (SetupL P Sid) (SetupR P)
    (ReceiverReal.PL P) (ReceiverReal.NL P) LA

abbrev IdealAdv (P : Params) (s : Sid) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held s 2) Position.party (BatchInput P) (OTOutput P.Output)
    (AuthenticatedForward.Back P) AuthenticatedForward.Reply AQ AR (SetupL P Sid) (SetupR P)
    (ReceiverReal.PL P) (AuthenticatedForward.BackL P) LA

abbrev Caller (P : Params) (s : Sid) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
    (fun k => Inside (outside (held s 2) Position.party {1}) (SetupL P Sid k))
    (Inside (outside (held s 2) Position.party {1}) (SetupR P)) (ReceiverReal.PL P) LA

abbrev Control (P : Params) := RoutedNetQ 2 (BatchInput P) (Schedule P)
abbrev Return (P : Params) := RoutedNetR (OTOutput P.Output) (Option (FS.Message P))
abbrev Lend (P : Params) (k : ℕ) := Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k)

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Serve the full routed adversary interface. The real sender ignores receiver
inputs. Network commands run the receiver simulator with the same memory. -/
def core (s : Sid) (encS : ProbComp P.EncCoins) :
    IdealAdv P s (Control P) (Return P) (Lend P) where
  Reg _ := ReceiverRuntime.Reg P Sid
  machine k C := {
    State := ReceiverRuntime.Memory P
    init := ((AuthenticatedForward.simulator s encS).machine k C).init
    handle
      | .inl _ => fun m => pure (.inl none, m)
      | .inr q => fun m =>
        (fun (r, m') => (Sum.inr r, m')) <$>
          (((AuthenticatedForward.simulator s encS).machine k C).handle q).run m }

/-- Attach the real adversary while preserving its own direct oracle access. -/
def simulator (s : Sid) (encS : ProbComp P.EncCoins) (A : RealAdv P s AQ AR LA) :
    IdealAdv P s AQ AR LA := compSim A (core s encS)

abbrev relay (P : Params) (s : Sid) :=
  dummy (held s 2) Position.party (SetupL P Sid) (SetupR P)
    (ReceiverReal.PL P) (ReceiverReal.NL P) (Out := OTOutput P.Output) (NR := Option (FS.Message P))

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]

/-- Exact simultaneous reduction to the same caller. It holds for arbitrary advice
and scheduling, without a runtime, oracle budget, or cryptographic premise. -/
theorem paired_exec (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool) :
    (Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol s encS keyS)
        A {1} Z k z,
     Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s encS A) {1} Z k z) =
    (Quantum.GlobalPort.exec (routedSetup s) (AuthenticatedReal.protocol s encS keyS)
        (relay P s) {1} (scopedJoint A {1} Z) k z,
     Quantum.GlobalPort.exec (routedSetup s) (AuthenticatedForward.protocol s)
        (core s encS) {1} (scopedJoint A {1} Z) k z) := by
  apply Prod.ext
  · exact (AuthenticatedReal.real_exec_eq s encS keyS A {1} Z k z).symm.trans
      (exec_eq_dummy _ _ A {1} Z k z)
  · exact (AuthenticatedLayout.exec_eq s (AuthenticatedForward.protocol s)
      (simulator s encS A) {1} Z k z).symm.trans (exec_compSim A (core s encS) _ _ {1} Z k z)

end EchoOT.BatchOT.Global.AuthenticatedReceiver
