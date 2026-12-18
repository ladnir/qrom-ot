import QromOT.Grouped.Certified.Sender.BootProof

/-! # X4: one corrupt-sender column reduces to a QPT word test

Audit 3 (`FOUR-WAY-PLAN3.md` §2.2) restated the leaf at the concrete four-way instance
(`encoding`, `setupPort`, `partyPort`, `rawReal`, `routedReal`) with the control cap `hcap`,
`control`: `sender_slot_reducesC`. It is proved from `sender_slot_reducesC_of_machine`
(`Sender/Assembly.lean`) and the obligation `sender_machine` (X4m2, proved by X4b′'s
`sender_machine_final`, `Sender/BootProof.lean`): the gate-form machine `SenderGateMachine` for every adversary, tester, auxiliary word, column, hybrid
set and row context the leaf quantifies over. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X4m2's obligation** (closed by X4b′, `sender_machine_final`): the gate-form sender machine, at the concrete instance, for
every adversary, tester, auxiliary word, column, hybrid set and row context of the leaf. -/
theorem sender_machine {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    SenderGateMachine sid external A Z z a B c :=
  sender_machine_final sid external hcap control A hA Z hZ z hz a B c

/-- **T-S, restated X4 leaf** (audit 3): one corrupt-sender column at the concrete instance,
for arbitrary column, hybrid set and row context. -/
theorem sender_slot_reducesC {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((encoding (Sid := Sid) k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k))
          ((shape k).bits.symm 0)) (B k) (a k)) (c k)) :=
  sender_slot_reducesC_of_machine sid external hcap control A hA Z hZ z hz a B c
    (sender_machine sid external hcap control A hA Z hZ z hz a B c)

end QromOT.BatchOT.Grouped.Lattice.FourWay
