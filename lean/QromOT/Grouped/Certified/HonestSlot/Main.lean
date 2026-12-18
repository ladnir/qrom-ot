import QromOT.Grouped.Certified.HonestSlot.Assembly
import QromOT.Grouped.Certified.HonestSlot.BootProof

/-! # X5: one honest-honest column reduces to a QPT word test

Audit 3 (`FOUR-WAY-PLAN3.md` §2.2) restated the leaf at the concrete four-way instance
(`encoding`, `setupPort`, `partyPort`, `rawReal`, `routedReal`) with the control cap `hcap`,
`control`: `honest_slot_reducesC`. It is proved from `honest_slot_reducesC_of_machine`
(`HonestSlot/Assembly.lean`) and the obligation `honest_machine` (X5m, proved by X5b's
`honest_machine_final`, `HonestSlot/BootProof.lean`): the machine `HonestMachine` for every adversary, tester, auxiliary word, branch and row context the
leaf quantifies over. -/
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

/-- **X5m's obligation** (closed by X5b, `honest_machine_final`): the both-honest slot machine, at the concrete instance, for
every adversary, tester, auxiliary word, branch and row context of the leaf. -/
theorem honest_machine {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    HonestMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z fake c :=
  honest_machine_final sid external hcap control A hA Z hZ z hz fake c

/-- **T-H, restated X5 leaf** (audit 3): one honest-honest column at the concrete instance. -/
theorem honest_slot_reducesC {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)
      wordTest k (honestTest k (encoding (Sid := Sid) k) sid (ctx k (z k)) (ctx.init k (z k)) fake)
        (c k)) :=
  honest_slot_reducesC_of_machine sid external hcap control A hA Z hZ z hz fake c
    (honest_machine sid external hcap control A hA Z hZ z hz fake c)

end QromOT.BatchOT.Grouped.Lattice.FourWay
