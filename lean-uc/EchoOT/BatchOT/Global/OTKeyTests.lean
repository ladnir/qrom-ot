import EchoOT.BatchOT.Global.OTSecurity
import EchoOT.BatchOT.Global.OTSampleCaller
import EchoOT.BatchOT.Global.OTLocalSender
import EchoOT.BatchOT.Global.OTLocalPassive

/-! # The key-game tests for the global batch OT security bound

Each test includes both public callers, their initial advice, and the private
sampling of auxiliary oracle tables. The accompanying bounds count public
queries. Running a test also incurs the cost of evaluating its oracle.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Wide (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) :=
  ReceiverWide.Register P (Z.Reg κ ⊕ A.Reg κ)

abbrev caller (sid : Sid) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (j : Case) (κ : ℕ) (z : List Bool) :=
  OTSampleCaller.caller sid ((OTFold.caller A j.parties Z) κ z)

abbrev advice (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (j : Case) (κ : ℕ) (z : List Bool) :=
  ReceiverWide.prepare (P := P) ((OTFold.caller A j.parties Z).init κ z)

def senderTest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg := Wide A Z
  wires _ := inferInstance
  init := advice A Z .sender
  prog κ z := FS.keyProgram encS keyS κ (ProbOracleComp.simulate FS.senderCall (caller sid A Z .sender κ z))

abbrev passiveAdapter := (FS.PassiveExchange.adapter (P := P)).liftRight
  (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

def honestTest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg κ := (Wide A Z κ ⊕ Empty) ⊕ Empty
  wires _ := inferInstance
  init κ z := zeroExtend (zeroExtend (advice A Z .honest κ z) (Wires.card Empty)) (Wires.card Empty)
  prog κ z := ((Passive.Key.R0P P encS keyS H).host _).link
    (((passiveAdapter (P := P)).host _).link (caller sid A Z .honest κ z))

/-- Exactly one read of the external key challenge suffices for the sender
reduction, regardless of the number of queries to the simulated global oracle. -/
theorem senderTest_one_read (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      ((senderTest sid encS keyS A Z) κ z) 1 := FS.keyProgram_oneRead encS keyS κ _

omit [Nonempty P.RowPub] in
/-- Run the actual global real experiment against the sampled local caller. -/
theorem real_local (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (j : Case) (hj : j.parties ≠ {1})
    (κ : ℕ) (z : List Bool) :
    real sid encS keyS A j Z κ z = (OTReal.localReal encS keyS κ j.parties).run
      (caller sid A Z j κ z) (advice A Z j κ z) := by
  rw [real,OTFold.real_execution sid encS keyS j.parties hj,OTReal.execution_eq_local sid encS keyS j.parties hj]
  exact (OTSampleCaller.run _ sid _ _).symm

end EchoOT.BatchOT.Global.OTSecurity
