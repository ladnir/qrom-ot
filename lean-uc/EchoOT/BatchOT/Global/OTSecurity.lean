import EchoOT.BatchOT.Global.OTFoldReal
import EchoOT.BatchOT.Global.OTRealExecution
import EchoOT.BatchOT.Global.SenderRuntimeHybrid

/-! # Global four-round OT experiments and corruption cases -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy

/-- Static corruption with at least one honest OT party. -/
inductive Case | honest | sender | receiver
  deriving DecidableEq

def Case.parties : Case → Finset (Fin 2)
  | .honest => ∅
  | .sender => {0}
  | .receiver => {1}

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Queries (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (j : Case)
    (κ : ℕ) (z : List Bool) (Q : ℕ) :=
  OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) ((OTFold.caller A j.parties Z) κ z) Q

abbrev real (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Adv P Sid AQ AR LA) (j : Case) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :=
  qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
    A j.parties Z κ z

abbrev ideal (sid : Sid) (S : OTReceiverTransport.IAdv P Sid AQ AR LA)
    (j : Case) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :=
  SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
    S j.parties Z κ z

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- Add the two callers' charged public queries at the actual corruption set. -/
theorem queries_add (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (j : Case)
    (κ : ℕ) (z : List Bool) {QA QZ : ℕ}
    (ha : OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .adversary)
      (ReceiverDummyCostsByCaller.track (OTFold.pin A j.parties) Z κ z) QA)
    (hz : OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .environment)
      (ReceiverDummyCostsByCaller.track (OTFold.pin A j.parties) Z κ z) QZ) :
    Queries A Z j κ z (QA + QZ) := ReceiverDummyCostsByCaller.joint_add _ Z κ z ha hz

/-- Specializing the common ideal simulator to a corrupt sender gives the
sender relay linked to the original adversary. -/
theorem ideal_sender (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (A : Adv P Sid AQ AR LA)
    (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    ideal sid (OTSimulator.simulator sid encS keyS cfg H A) .sender Z κ z =
      ideal sid (SenderRuntime.simulator sid keyS cfg) .sender (OTFold.caller A {0} Z) κ z := by
  refine Eq.trans ?_ (OTFold.ideal_execution sid (SenderRuntime.simulator sid keyS cfg) A {0} Z κ z)
  unfold ideal Case.parties SetupPorts.exec qgExec qgExecMachine
  rfl

/-- In the honest case the simulator only reads the public oracle. -/
theorem ideal_honest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (A : Adv P Sid AQ AR LA)
    (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    ideal sid (OTSimulator.simulator sid encS keyS cfg H A) .honest Z κ z =
      ideal sid (PassiveRuntime.simulator sid encS H) .honest (OTFold.caller A ∅ Z) κ z := by
  refine Eq.trans ?_ (OTFold.ideal_execution sid (PassiveRuntime.simulator sid encS H) A ∅ Z κ z)
  unfold ideal Case.parties SetupPorts.exec qgExec qgExecMachine
  rfl

/-- The receiver bound for the shared OT simulator and its actual global UC
experiments at the event that the environment returns one. -/
theorem receiver (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (he : encS.eval = P.encLaw) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (Q : ℕ)
    (c : ℝ) (hc : 0 < c) (hq : Queries A Z .receiver κ z Q) :
    |((real sid encS keyS A .receiver Z κ z) true).toReal -
     ((ideal sid (OTSimulator.simulator sid encS keyS cfg H A) .receiver Z κ z) true).toReal| ≤
        Receiver.Case.clippedReceiverBound H c Q Q := by
  unfold real ideal Case.parties
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    OTSimulator.receiver sid encS keyS he cfg H A Z κ z {true} Q c hc hq

end EchoOT.BatchOT.Global.OTSecurity
