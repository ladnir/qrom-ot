import EchoOT.BatchOT.Global.AuthenticatedReceiver
import EchoOT.BatchOT.Global.SenderRuntime
import EchoOT.BatchOT.Global.AuthSenderHost

/-! The corrupt-sender simulator uses the native authenticated oracle and submits
the entire first-flight write to the private command of wrapped ideal OT. -/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes Position)
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout
open EchoOT.BatchOT.CorruptSender (SimConfig)
open ReceiverRuntime (W Reg)

variable {P : Params} {Sid : Type} [Session Sid]

/-- Preserve the controller operations. Public evaluation has the adversarial
origin. A programming command passes through the same corruption guard as the
historical endpoint, then carries its typed assignments on the private port. -/
def redirect (s : Sid) (C : Finset (Fin 2)) :
    (q : QOp (W P Sid) ⊕ (Σ g,
        Sum.elim (SenderRuntime.NetworkL P)
          (Programmable.PublicLend (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P)) g ↪ W P Sid)) →
      AuthenticatedForward.Run P s C (SenderRuntime.RuntimeSpec P Sid q)
  | .inl op => ProbOracleComp.query (spec := AuthenticatedForward.Ports P s C) (.inl op)
  | .inr ⟨.inr .eval, e⟩ =>
    ProbOracleComp.query (spec := AuthenticatedForward.Ports P s C)
      (.inr ⟨.inr (⟨.adversary, trivial⟩, .eval), e⟩)
  | .inr ⟨.inl (.inl q), e⟩ =>
    ProbOracleComp.query (spec := AuthenticatedForward.Ports P s C) (.inr ⟨.inl (.inl q), e⟩)
  | .inr ⟨.inl (.inr (.inl q)), e⟩ =>
    ProbOracleComp.query (spec := AuthenticatedForward.Ports P s C) (.inr ⟨.inl (.inr (.inl q)), e⟩)
  | .inr ⟨.inl (.inr (.inr req)), e⟩ =>
    if C = {OTEndpoint.principal req.role} then
      ProbOracleComp.query (spec := AuthenticatedForward.Ports P s C)
        (.inr ⟨.inl (.inr (.inr (batch req))), e⟩)
    else pure (.inr (.inr false))

open AuthenticatedReceiver (IdealAdv Control Return Lend RealAdv)
variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- The routed controller uses the same register, memory and initial sampler
as the historical simulator. Corrupt party inputs leave its state unchanged. -/
def core (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    IdealAdv P s (Control P) (Return P) (Lend P) where
  Reg _ := Reg P Sid
  machine k C := {
    State := SenderRuntime.Memory P
    init := ((SenderRuntime.simulator s keyS cfg) k C).init
    handle
      | .inl _ => fun m => pure (.inl none, m)
      | .inr q => fun m =>
        (fun (r, m') => (Sum.inr r, m')) <$>
          ProbOracleComp.simulate (redirect s C) (SenderRuntime.step s cfg q m) }

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- Attach the adversary, preserving its own direct public oracle access. -/
def simulator (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (A : RealAdv P s AQ AR LA) : IdealAdv P s AQ AR LA :=
  AuthenticatedAbsorb.compSim A (core s keyS cfg)

open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open AuthenticatedAbsorb

abbrev Caller (P : Params) (s : Sid) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
    (fun k => Inside (outside (held s 2) Position.party {0}) (SetupL P Sid k))
    (Inside (outside (held s 2) Position.party {0}) (SetupR P)) (ReceiverReal.PL P) LA

variable [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty {Δ : P.L // P.π Δ = 1}]

/-- Both authenticated endpoints use the same scoped caller after absorption.
The scoped caller retains arbitrary advice and all authorized foreign writes. -/
theorem paired_exec (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ)
    (z : List Bool) :
    (Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol s encS keyS)
        A {0} Z k z,
     Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s keyS cfg A) {0} Z k z) =
    (Quantum.GlobalPort.exec (routedSetup s) (AuthenticatedReal.protocol s encS keyS)
        (AuthenticatedReceiver.relay P s) {0} (scopedJoint A {0} Z) k z,
     Quantum.GlobalPort.exec (routedSetup s) (AuthenticatedForward.protocol s)
        (core s keyS cfg) {0} (scopedJoint A {0} Z) k z) := by
  apply Prod.ext
  · exact (AuthenticatedReal.real_exec_eq s encS keyS A {0} Z k z).symm.trans
      (exec_eq_dummy _ _ A {0} Z k z)
  · exact (AuthenticatedLayout.exec_eq s (AuthenticatedForward.protocol s)
      (simulator s keyS cfg A) {0} Z k z).symm.trans
      (exec_compSim A (core s keyS cfg) _ _ {0} Z k z)


end EchoOT.BatchOT.Global.AuthSender
