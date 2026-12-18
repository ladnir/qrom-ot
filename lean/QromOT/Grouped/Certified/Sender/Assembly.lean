import QromOT.Grouped.Certified.Sender.AssemblyAux.Machine
import QromOT.Grouped.Certified.Sender.AssemblyAux.Ports
import QromOT.Grouped.Certified.Reduction.Gate.Run

/-! # X4f: assembly of the corrupt-sender slot

The corrupt-sender leaf (restated by audit 3 as `sender_slot_reducesC`, concrete ports with
`hcap`, `control`) is reduced to **one machine obligation**.

**General ports** (`Sender/AssemblyAux/Machine.lean`): `sender_slot_of_machine` proves the
statement of the old stub `sender_slot_reduces`, verbatim (with `[Global.Session Sid]`), from

* `SlotPorts …` (`Sender/AssemblyAux/Common.lean`): normalizations, lend cards and reply caps
  of the ports (what `caller_budget` consumes) and `writes` (programming request words have one
  bit per cell); and
* `SenderMachine … A Z z a B c` (the obligation of X4m2): for all polynomial budgets `q`
  (public evaluations) and `limit` (programmed cells) of the caller, a `SenderMachineAt`: a
  certified closed family hosted under `fixedCaller A Z z` with a polynomial side word `side`
  (`SlotCore`) whose run, booted from the input word `slotInput z side c k (tapeWord t) x =
  ((tapeWord t, (contextWord k (c k), (z k, side k))), x)`, is X4t's `fixedTest` on tape `t` at
  the challenge word `assembleWord (k, encProd (contextWord k (c k), x))`.

The pipeline: `slot_budget` (`caller_budget` and the write budget from the query-length clock,
same argument as audit 3's `caller_budget_write`), `joint_allowed` (the `E.allowed sid {0}`
hypothesis of X4t holds for the joint caller unconditionally), `hosted_test`
(`IsQPTWithAdvice.linkInput`, `closed_test` with projection `callerAux`), and
`sender_mixture_aux` (`Sender/MixtureAux.lean`, A3-C) with side input `(z k, side k)`.

**Concrete instance** (this file): at `encoding`, `setupPort`, `partyPort`, `rawReal`,
`routedReal`,

* `SenderGateAt`/`SenderGateMachine`: X4m2's obligation in the **gate form**: the run equality
  is with X4g2's clean gate machine `gateSender G sid lg li t b B a ch s` (per parameter, tape and
  sample, for some gate family `G`, covering lists `lg`, `li` and scratch `s` covering the
  family's work at every cache of at most `limit k` cells);
* `SenderGateMachine.machine`: the gate form gives `SenderMachine` (`fixedTest_gate`; the write
  budget `limit` is exactly the hypothesis `IsCostBounded (portCost writePrice)` of `clean_run`);
* **`sender_slot_reducesC_of_machine`**: the statement of audit 3's `sender_slot_reducesC`
  (concrete ports, control cap `hcap`, `control`), from `SenderGateMachine`; the port facts are
  `slotPorts_four_way` (`Sender/AssemblyAux/Ports.lean`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open FS.Growing FS.Growing.Regev Certified Certified.Gate Certified.Direct
open Cslib.Encoding (encProd encBits)
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open Computational.Global in
/-- **X4m2's obligation at fixed budgets, gate form** (concrete ports). -/
structure SenderGateAt
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (z : ℕ → List Bool) (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A)
    (c : ∀ k, Context k) (q limit : ℕ → ℕ) : Type 1
    extends SlotCore encoding sid setupPort (LA := LA) external partyPort rawReal routedReal A Z z
    where
  /-- **The run equality, gate form**, per parameter `k`, tape `t` and sample `x` (challenge
  `ch = challengeOf k (assembleWord (k, encProd (contextWord k (c k), x)))`, slot
  `b = (shape k).bits.symm 0`): for some gate family `G`, lists `lg`, `li` covering the matrix
  rows and bank indices, and scratch `s` covering the family's work at every cache of at most
  `limit k` cells, the booted machine against the caller runs as the clean gate machine
  `gateSender G sid lg li t b (B k) (a k) ch s`. -/
  run : ∀ k (t : SenderTape Sid k (q k)) (x : List Bool),
    ∃ (G : GateCircuit Sid) (lg : List (shape k).G) (li : List (shape k).Index) (s : ℕ),
      (∀ j, j ∈ lg) ∧ (∀ j, j ∈ li) ∧
      (∀ cache : CacheList (shape k) Sid, cache.length ≤ limit k →
        G.work (cacheParam k sid t.seed t.foreign
          (tapePatch lg li t ((shape k).bits.symm 0) (B k) (a k)
            (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))))
          cache) ≤ s) ∧
      ({Mach k ∅ with init := boot k (slotInput z side c k (tapeWord Sid k (q k) t) x)} :
          QMachine _ _ _ _ _).run
        (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
        ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k)) =
      (gateSender G sid lg li t ((shape k).bits.symm 0) (B k) (a k)
        (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) s).run
        (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
        ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k))

open Computational.Global in
/-- **X4m2's obligation, gate form** (concrete ports): `SenderGateAt` at every pair of
polynomial budgets that bound the caller's public evaluations and programmed cells. -/
def SenderGateMachine
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (z : ℕ → List Bool) (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A)
    (c : ∀ k, Context k) : Prop :=
  ∀ q limit : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded limit →
    (∀ k, OracleComp.IsCostBounded ((encoding (Sid := Sid) k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k)) (q k)) →
    (∀ k, OracleComp.IsCostBounded (portCost (writePrice (S := shape k) (Sid := Sid)))
      (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k)) (limit k)) →
    Nonempty (SenderGateAt sid external A Z z a B c q limit)

open Computational.Global in
/-- **The gate form gives the general obligation** (`fixedTest_gate`, with the write budget of
the caller as the budget of `clean_run`). -/
theorem SenderGateMachine.machine
    {A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork}
    {Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0}}
    {z : ℕ → List Bool} {a : ∀ k, (shape k).A} {B : ∀ k, Finset (shape k).A}
    {c : ∀ k, Context k} (h : SenderGateMachine sid external A Z z a B c) :
    SenderMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z a B c := by
  intro q limit hq hl hcount hwrite
  obtain ⟨M⟩ := h q limit hq hl hcount hwrite
  refine ⟨{ M.toSlotCore with run := fun k t x => ?_ }⟩
  obtain ⟨G, lg, li, s, hg, hi, hs, e⟩ := M.run k t x
  exact e.trans (fixedTest_gate G sid hg hi t _ _ _ _ hs (hwrite k) _).symm

open Computational.Global in
/-- **X4f at the concrete four-way instance**: `sender_slot_reducesC` (audit 3) at `encoding`, `setupPort`,
`partyPort`, `rawReal`, `routedReal`, from the control cap and X4m2's gate-form obligation. -/
theorem sender_slot_reducesC_of_machine {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k)
    (machine : SenderGateMachine sid external A Z z a B c) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((encoding (Sid := Sid) k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k))
          ((shape k).bits.symm 0))
        (B k) (a k)) (c k)) :=
  sender_slot_of_machine encoding sid setupPort external partyPort rawReal routedReal
    (slotPorts_four_way sid external hcap control) A hA Z hZ z hz a B c machine.machine

end QromOT.BatchOT.Grouped.Lattice.FourWay
