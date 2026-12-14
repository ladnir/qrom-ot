import QromOT.Efficiency.Execution.RealElementary
import QromOT.Efficiency.Execution.RealExec

/-! # Lowered native real authenticated OT -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :=
  CertifiedRealElementary.protocol sid encS keyS

/-- The elementary real OT has exactly the original execution law with
every authenticated setup, adversary, environment and static corruption set. -/
theorem exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type} (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (G : QGlobalSetup (fun k => Stamped (Position Sid 2) (SetupL P Sid k))
      (Stamped (Position Sid 2) (SetupR P)))
    (A : Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held sid 2) Position.party C) (SetupL P Sid k))
      (Inside (outside (held sid 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G (protocol sid encS keyS) A C Z k z =
      Quantum.GlobalPort.exec G (AuthenticatedReal.protocol sid encS keyS) A C Z k z :=
  CertifiedRealExec.exec_eq _ G A C Z k z

end QromOT.BatchOT.Global.CertifiedReal
