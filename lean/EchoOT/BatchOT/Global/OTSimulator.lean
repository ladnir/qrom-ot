import EchoOT.BatchOT.Global.OTReceiverTransport
import EchoOT.BatchOT.Global.SenderRuntime
import EchoOT.BatchOT.Global.PassiveRuntime

/-! # One simulator for the static corruption cases of global batch OT -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTSimulator
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Simulator := OTReceiverTransport.IAdv P Sid AQ AR LA
abbrev Relay := OTReceiverTransport.IAdv P Sid (ReceiverRuntime.Schedule P)
  (Option (FS.Message P)) (ReceiverWrite.ClassicalL (ReceiverRuntime.Schedule P))

/-- Run the original adversary inside the simulator, forwarding its scheduling
requests to the chosen relay and its public calls to the original oracle. -/
def fold (A : Adv P Sid AQ AR LA) (B : Relay (P := P) (Sid := Sid)) :
    Simulator (P := P) (Sid := Sid) (AQ := AQ) (AR := AR) (LA := LA) where
  Reg κ := A.Reg κ ⊕ B.Reg κ
  machine κ C := (ReceiverDummyIdeal.clean (A κ C)).comp ((B κ C).passRight)

/-- Choose the simulation machine from the static corruption set. Each
branch retains the original adversary and uses the same private wire type. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : Adv P Sid AQ AR LA) : Simulator (P := P) (Sid := Sid) (LA := LA) (AR := AR) where
  Reg κ := A.Reg κ ⊕ ReceiverRuntime.Reg P Sid
  machine κ C :=
    if C = {1} then
      (OTReceiverTransport.adapt (ReceiverDummyIdeal.simulator sid encS A)) κ C
    else if C = {0} then
      (fold A (SenderRuntime.simulator sid keyS cfg)) κ C
    else (fold A (PassiveRuntime.simulator sid encS H)) κ C

/-- Every event in the corrupt-receiver global experiment obeys the existing
bound when the parties and simulator use the common OT protocols. -/
theorem receiver (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool)
    (E : Set Bool) (Q : ℕ) (c : ℝ) (hc : 0 < c) (hq : ReceiverUC.PublicQueries A Z κ z Q) :
    |((qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
        A {1} Z κ z).toOuterMeasure E).toReal -
      ((SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (simulator sid encS keyS cfg H A) {1} Z κ z).toOuterMeasure E).toReal| ≤
      Receiver.Case.clippedReceiverBound H c Q Q := by
  rw [OTReal.receiver_execution]
  have hid : SetupPorts.exec (canonicalSetup P Sid)
        (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (simulator sid encS keyS cfg H A) {1} Z κ z =
      SetupPorts.exec (canonicalSetup P Sid)
        (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
        (ReceiverDummyIdeal.simulator sid encS A) {1} Z κ z := by
    apply Eq.trans _ (OTReceiverTransport.execution_eq sid (ReceiverDummyIdeal.simulator sid encS A) {1} Z κ z)
    unfold SetupPorts.exec qgExec qgExecMachine
    rfl
  rw [hid,ReceiverDummyReal.execution_eq,ReceiverDummyIdeal.execution_eq]
  exact ReceiverGlobalBound.receiver_real_ideal sid encS keyS hS H hc (joint A Z) κ z E hq

end EchoOT.BatchOT.Global.OTSimulator
