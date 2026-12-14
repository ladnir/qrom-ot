import EchoOT.BatchOT.Global.AuthenticatedLayout
import EchoOT.BatchOT.Global.OTReal

/-! # Native real OT with authenticated global hash calls -/

noncomputable section

namespace EchoOT.BatchOT.Global.AuthenticatedReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid]

private def readParty : (Fin 2 × BatchInput P) ⊕ Schedule P → Fin 2
  | .inl (i, _) => i
  | .inr (.deliver i) => i
  | .inr (.inject i _) => i + 1
  | .inr (.read i) => i

private abbrev scopedHash (P : Params) (W : Type) (k : ℕ) (target : Sid) :=
  QPorts W (Inside (held target 2) (SetupL P Sid k)) (Inside (held target 2) (SetupR P))

private def stampRead {W : Type} (k : ℕ) (target : Sid) (i : Fin 2) :
    (q : QOp W ⊕ (Σ g : Programmable.Public, ReceiverReal.SetupL P Sid k g ↪ W)) →
      ProbOracleComp (scopedHash P W k target)
        (QPorts W (ReceiverReal.SetupL P Sid k) Programmable.PublicSpec q)
  | .inl op => ProbOracleComp.query (spec := scopedHash P W k target) (.inl op)
  | .inr ⟨.eval, e⟩ =>
    ProbOracleComp.query (spec := scopedHash P W k target)
      (.inr ⟨(⟨⟨target, some i⟩, rfl⟩, .eval), e⟩)

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The existing real protocol with the same state, random tapes and network handler.
The private reads are attributed to the active party, which is the recipient when a
corrupted party injects a message. Device operations and borrowed wires are unchanged. -/
def protocol (target : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (fun k => Inside (held target 2) (SetupL P Sid k)) (Inside (held target 2) (SetupR P))
      (fun _ => ReceiverReal.Reg P Sid) (ReceiverReal.PL P) (ReceiverReal.NL P) :=
  fun k C => {
    State := (OTReal.protocol target encS keyS k C).State
    init := (OTReal.protocol target encS keyS k C).init
    handle q s := ProbOracleComp.simulate (stampRead k target (readParty q))
      (((OTReal.protocol target encS keyS k C).handle q).run s) }

/-- The actual native real OT has the same initialized adaptive execution with the
five routed hash tables as with the shared authenticated programmable resource. -/
theorem real_exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type} (target : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held target 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held target 2) Position.party C) (SetupL P Sid k))
      (Inside (outside (held target 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (routedSetup (P := P) target) (protocol target encS keyS) A C Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) (protocol target encS keyS) A C Z k z :=
  AuthenticatedLayout.exec_eq target (protocol target encS keyS) A C Z k z

end EchoOT.BatchOT.Global.AuthenticatedReal
