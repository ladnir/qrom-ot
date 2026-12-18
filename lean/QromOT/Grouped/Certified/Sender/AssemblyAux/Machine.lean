import QromOT.Grouped.Certified.Sender.AssemblyAux.Common
import QromOT.Grouped.Certified.Sender.MixtureAux

/-! # X4f: the corrupt-sender slot from one machine obligation (general ports)

* **`SenderMachineAt … q limit`**: the data X4m2 must supply for the corrupt-sender column
  `(a, B, c)` against the joint caller `Y k = joint (A k) {0} (Z k) k (z k)`, `ρ k = (joint (A k)
  {0} (Z k)).init k (z k)`, given polynomial budgets `q` (public evaluations, the tape size of
  X4t) and `limit` (programmed cells, X4g2's write budget): a `SlotCore` (closed machine family
  hosted under `fixedCaller A Z z`, side word, boot, certificate, PPT boot, reply bound) and the
  run equality with X4t's `fixedTest` on every tape and sample.
* **`SenderMachine`**: `SenderMachineAt` for all polynomial budgets the caller satisfies.
* **`sender_slot_of_machine`**: the statement of `sender_slot_reduces` (general ports) from
  `SlotPorts` and `SenderMachine` (`slot_budget`, `hosted_test`, `joint_allowed`,
  `sender_mixture_aux` with side input `sideAux z side`).

The session type carries `[Global.Session Sid]` (it fixes the foreign-seed code of the tape,
`SenderTape`/`tapeWord`); the stub's `[Fintype Sid]` is its projection.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open FS.Growing FS.Growing.Regev
open Cslib.Encoding (encProd encBits encBool)
open scoped Classical NNReal
open Turing.MultiTapeTM

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

variable (party : PartyPort)
variable (raw : RawPort realNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))

open DepWordInterface Computational.Global in
/-- **X4m2's obligation at fixed budgets.** For the corrupt-sender column `(a, B, c)` of the joint
caller `Y k = joint (A k) {0} (Z k) k (z k)` (initial state `ρ k = (joint (A k) {0} (Z k)).init k
(z k)`), at the public-evaluation budget `q` and the write budget `limit`. -/
structure SenderMachineAt
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) {0})
    (z : ℕ → List Bool) (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A)
    (c : ∀ k, Context k) (q limit : ℕ → ℕ) : Type 1
    extends SlotCore E sid port (LA := LA) external party raw rwords A Z z where
  /-- **The run equality**, per parameter, tape and sample: booted from the input word of tape
  `t` and sample `x`, the machine against the caller has the law of X4t's fixed-tape test at the
  challenge word `assembleWord (k, encProd (contextWord k (c k), x))`. -/
  run : ∀ k (t : SenderTape Sid k (q k)) (x : List Bool),
    ({Mach k ∅ with init := boot k (slotInput z side c k (tapeWord Sid k (q k) t) x)} :
        QMachine _ _ _ _ _).run
      (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
      ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k)) =
    fixedTest (E k) sid (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
      ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k)) ((shape k).bits.symm 0)
      (B k) (a k) t (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))

open DepWordInterface Computational.Global in
/-- **X4m2's obligation**: `SenderMachineAt` at every pair of polynomial budgets that bound the
caller's public evaluations (`(E k).count`) and programmed cells (`portCost writePrice`). The
machine may depend on the budgets (e.g. the scratch of the clean gate family on `limit`). -/
def SenderMachine
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) {0})
    (z : ℕ → List Bool) (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A)
    (c : ∀ k, Context k) : Prop :=
  ∀ q limit : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded limit →
    (∀ k, OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k)) (q k)) →
    (∀ k, OracleComp.IsCostBounded (portCost (Direct.writePrice (S := shape k) (Sid := Sid)))
      (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k)) (limit k)) →
    Nonempty (SenderMachineAt E sid port (LA := LA) external party raw rwords A Z z a B c q limit)

/-- **X4f: the corrupt-sender slot from the port facts and the machine obligation.** The
conclusion is the statement of `sender_slot_reduces`, verbatim. -/
theorem sender_slot_of_machine
    (ports : SlotPorts E sid port (LA := LA) external party raw rwords)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) {0})
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k)
    (machine : SenderMachine E sid port (LA := LA) external party raw rwords A Z z a B c) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((E k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k)) ((shape k).bits.symm 0))
        (B k) (a k)) (c k)) := by
  obtain ⟨adv, ha, q, limit, hq, hl, hcost⟩ :=
    slot_budget E sid port external party raw rwords ports A hA {0} Z hZ z hz
  obtain ⟨M⟩ := machine q limit hq hl (fun k => (hcost k).1) (fun k => (hcost k).2)
  obtain ⟨T, hT, hrun⟩ :=
    hosted_test E sid port external party raw rwords A Z z ha M.toSlotCore
  refine sender_mixture_aux sid E (fun k => Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
    (fun k => (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k))
    (fun k => joint_allowed (E k) sid {0} (A k) (Z k) k (z k)) hq (fun k => (hcost k).1)
    (fun k => (shape k).bits.symm 0) B a c (sideAux z M.side) (sideAux_length_poly hz M.side_poly)
    adv.interleave.interleave T hT fun k t x => ?_
  have h := hrun k (slotInput z M.side c k (tapeWord Sid k (q k) t) x)
  rw [callerAux_slotInput] at h
  exact h.trans (M.run k t x)

end QromOT.BatchOT.Grouped.Lattice.Certified
