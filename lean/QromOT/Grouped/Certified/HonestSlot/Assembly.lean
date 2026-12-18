import QromOT.Grouped.Certified.HonestSlot.AssemblyAux.Machine
import QromOT.Grouped.Certified.Sender.AssemblyAux.Ports

/-! # X5f: assembly of the both-honest slot

The both-honest leaf (stub `HonestSlot/Main.lean`, restated by audit 3 as
`honest_slot_reducesC`) is reduced to **one machine obligation**.

**General ports** (`HonestSlot/AssemblyAux/Machine.lean`): `honest_slot_of_machine` proves the
old stub's statement, verbatim (with `[Global.Session Sid]`), from `SlotPorts …` and

* `HonestMachine … A Z z fake c` (the obligation of X5m): for all polynomial budgets `q`
  (public evaluations) and `limit` (programmed cells) of the caller, an `HonestMachineAt`: a
  certified closed family hosted under `fixedCaller A Z z` with a polynomial side word `side`
  (`SlotCore`) whose run, booted from the input word `slotInput z side c k (tapeWord t) x`, is
  X5t's `fixedHonest … fake t` at the challenge word `assembleWord (k, encProd (contextWord k
  (c k), x))`.

The pipeline is the sender's with `honest_mixture_aux` (`HonestSlot/MixtureAux.lean`); no
`E.allowed` hypothesis is needed (X5m can still use `joint_allowed … ∅` for S4's
`fixedHonest_book`/`fixedHonest_lazy`).

**Concrete instance** (this file): **`honest_slot_reducesC_of_machine`**, the statement of
audit 3's `honest_slot_reducesC` at `encoding`, `setupPort`, `partyPort`, `rawReal`,
`routedReal`, from the control cap and `HonestMachine`.
-/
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

open Computational.Global in
/-- **X5f at the concrete four-way instance**: `honest_slot_reducesC` (audit 3) at `encoding`, `setupPort`,
`partyPort`, `rawReal`, `routedReal`, from the control cap and X5m's obligation. -/
theorem honest_slot_reducesC_of_machine {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k)
    (machine : HonestMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z fake c) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)
      wordTest k (honestTest k (encoding (Sid := Sid) k) sid (ctx k (z k)) (ctx.init k (z k)) fake)
        (c k)) :=
  honest_slot_of_machine encoding sid setupPort external partyPort rawReal routedReal
    (slotPorts_four_way sid external hcap control) A hA Z hZ z hz fake c machine

end QromOT.BatchOT.Grouped.Lattice.FourWay
