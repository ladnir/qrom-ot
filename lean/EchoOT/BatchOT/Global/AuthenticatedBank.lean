import EchoOT.BatchOT.Global.AuthenticatedReceiver
import EchoOT.BatchOT.Global.ReceiverSessionLaw

/-! # Isolating the target table in the two authenticated executions

The two programs include all caller activations. They are fixed before sampling
any table. Each program still interacts with the same mutable, authenticated
setup, even when the session has not received its first input.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed]

abbrev Script (P : Params) (Sid W : Type) [Session Sid] :=
  ProbOracleComp (QPorts W (Stamped (Position Sid 2) (SetupL P Sid 0))
    (Stamped (Position Sid 2) (SetupR P))) Bool

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- Start from a fixed four-domain bank with empty overwrite cache.
All later operations use the native handler, including controller writes. -/
def fromBank (k : ℕ) (Y : Script P Sid W) (ρ : DeviceState (Wires.card W) Ref Unit)
    (t : Sid → FixedTables.Tables P) : PMF Bool :=
  (ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
    (Prod.fst <$> ((nativeSetup P Sid k).host W).runFrom Y
      ⟨readTables t, ProgrammableRO.empty⟩)
    (zeroExtend ρ (Wires.card Empty))).map Prod.fst

/-- The target's fresh tables can be sampled last, even if the caller is
entangled with a reference and later uses coherent addresses across sessions. -/
theorem run_split (s : Sid) (k : ℕ) (Y : Script P Sid W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (nativeSetup P Sid k).run Y ρ =
      (Programmable.independentTables P Sid).eval.bind fun b =>
        (ReceiverSessionLaw.single P).bind fun t => fromBank k Y ρ (Function.update b s t) := by
  rw [QMachine.run_eq_bind, native_init, PMF.bind_map]
  exact ReceiverSessionLaw.resample s (fromBank k Y ρ)

/-- Sample the packet-binding function separately. This equality occurs at
initialization, before any reads. It does not resample a queried cell. -/
theorem run_bind_split (s : Sid) (k : ℕ) (Y : Script P Sid W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (nativeSetup P Sid k).run Y ρ =
      (Programmable.independentTables P Sid).eval.bind fun b =>
        (Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun h =>
          fromBank k Y ρ (ReceiverTableLaw.putBind b s h) := by
  rw [QMachine.run_eq_bind, native_init, PMF.bind_map]
  exact ReceiverTableLaw.target_resample s (fromBank k Y ρ)

variable {IQ IR : Type} {O : ℕ → Type} [∀ k, Wires (O k)] {LI : ℕ → IQ → Type}
  {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- Isolate the binding function in a full execution with an arbitrary scoped
endpoint. The program contains the protocol and the adversary, so its reads
include internal uses of the global oracle. -/
theorem exec_bind_split (s : Sid)
    (π : QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) IQ IR
      (fun k => Inside (held s 2) (SetupL P Sid k)) (Inside (held s 2) (SetupR P))
      O (ReceiverReal.PL P) LI)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held s 2) Position.party (BatchInput P)
      (OTOutput P.Output) IQ IR AQ AR (SetupL P Sid) (SetupR P) (ReceiverReal.PL P) LI LA)
    (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) π A {1} Z k z =
      (Programmable.independentTables P Sid).eval.bind fun b =>
        (Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun h =>
          fromBank k (setupProgram π A {1} Z k z)
            (zeroExtend ((joint A {1} Z).init k z) (Wires.card (O k)))
            (ReceiverTableLaw.putBind b s h) := by
  rw [exec_eq_setup_run]
  exact run_bind_split s k _ _

end EchoOT.BatchOT.Global.AuthenticatedReceiver
