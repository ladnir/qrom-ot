import QromOT.Grouped.Certified.Sizes
import QromOT.Grouped.Certified.Controller.StateAux.MemorySlots

/-! # X3s1: the state codes of the controller and the simulator

`StateCode X` bundles a code family for `X k` with a polynomial-time width (`HasWidth`), uniform
validation (`HasValidation`: membership of a word in the image of the code is decided in
polynomial time; a non-codeword decodes to `none` under `BitCode.dec`) and an explicit default
whose word is computable from `k` (`DefaultWord`).

Instances (`StateAux/*`):

* `tapeCodeX3 : StateCode (Sim.Tape ∘ shape)`: X2a's `Sample.tapeCode`; default: the tape the
  all-zero word decodes to (`SimState.tapeDefault`, an `Option.get` of the decoder);
* `stageCodeX3 : StateCode (Sim.Stage ∘ shape)`: tagged, padded to the widest payload; default
  `start` (all zeros);
* `simMemoryCodeX3 : StateCode (Sim.Memory ∘ shape)`: `tape ++ stage ++ fromSender ++
  fromReceiver` (`SimState.simMemory_word`); default: default tape, `start`, empty mailboxes;
* `mailCodeX3 : StateCode (Encoding.Mail ∘ shape)`: the two mailboxes; default `(none, none)`.

Every word of a `StateCode` has the fixed width of the code (`StateCode.fixed`, growth `0`), and
the width is polynomial in `k` (`StateCode.width_poly`, `StateCode.word_poly`).

The field reads and updates are the slots of `StateAux/TapeSlots.lean` and
`StateAux/MemorySlots.lean` (`SimState.simTape`, `simStage`, `simFromSender`,
`simFromReceiver`, `simKeys`, `simRKey`, ..., `mailFromSender`, `mailFromReceiver`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global.CertifiedPartyUniform (HasWidth HasValidation)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedFixedCodec (DefaultWord)

/-- A fixed-width state code family with uniform width, validation and default. -/
structure StateCode (X : ℕ → Type) where
  code : ∀ k, BitCode (X k)
  width : HasWidth code
  valid : HasValidation code
  dflt : DefaultWord code

namespace StateCode

variable {X : ℕ → Type} (c : StateCode X)

/-- **Fixed width**: every word has the width of the code (growth `0`). -/
theorem fixed (k : ℕ) (x : X k) : (word (c.code k) x).length = (c.code k).width :=
  QromOT.BatchOT.Global.CertifiedPartyUniform.length_word _ _

/-- **Width bound**: the width is polynomial in `k`. -/
theorem width_poly : PolynomiallyBounded (fun k => (c.code k).width) :=
  FourWay.ppt_bound c.width

/-- Every word is bounded by the polynomial width. -/
theorem word_poly : ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧
    ∀ k (x : X k), (word (c.code k) x).length ≤ size k :=
  ⟨_, c.width_poly, fun k x => (c.fixed k x).le⟩

end StateCode

open FourWay.SimState

/-- The simulator tape (X2a's `tapeCode`). -/
def tapeCodeX3 : StateCode (fun k => Sim.Tape (shape k)) :=
  ⟨tape, width_tape, valid_tape, tapeDefault⟩

/-- The simulator stage. -/
def stageCodeX3 : StateCode (fun k => Sim.Stage (shape k)) :=
  ⟨stage, width_stage, valid_stage, stageDefault⟩

/-- **The simulator memory** (the state of `Sim.single C` for `C = {0}, {1}`). -/
def simMemoryCodeX3 : StateCode (fun k => Sim.Memory (shape k)) :=
  ⟨simMemoryCode, width_simMemoryCode, valid_simMemoryCode, simMemoryDefault⟩

/-- **The mailbox** (the state of the full-corruption controller). -/
def mailCodeX3 : StateCode (fun k => Encoding.Mail (shape k)) :=
  ⟨mailCode, width_mailCode, valid_mailCode, mailDefault⟩

@[simp] theorem tapeCodeX3_code : tapeCodeX3.code = FourWay.Sample.tapeCode := rfl
@[simp] theorem stageCodeX3_code : stageCodeX3.code = stage := rfl
@[simp] theorem simMemoryCodeX3_code : simMemoryCodeX3.code = simMemoryCode := rfl
@[simp] theorem mailCodeX3_code : mailCodeX3.code = mailCode := rfl

theorem simMemoryCodeX3_dflt (k : ℕ) :
    simMemoryCodeX3.dflt.val k = { tape := tapeDefault.val k } := rfl
theorem mailCodeX3_dflt (k : ℕ) : mailCodeX3.dflt.val k = (none, none) := rfl

/-- The simulator-memory width is the sum of its field widths. -/
theorem simMemory_width (k : ℕ) : (simMemoryCode k).width =
    (FourWay.Sample.tapeCode k).width + ((stage k).width +
      ((FourWay.State.memMail k).width + (FourWay.State.memMail k).width)) := rfl

theorem mail_width (k : ℕ) : (mailCode k).width =
    (FourWay.State.memMail k).width + (FourWay.State.memMail k).width := rfl

/-- **Polynomial bound** for the three state types of the controller (mailbox, honest memory,
simulator memory): one polynomial bounds every word. -/
theorem controller_state_poly : ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧
    (∀ k (m : Encoding.Mail (shape k)), (word (mailCode k) m).length ≤ size k) ∧
    (∀ k (m : (shape k).Memory), (word (FourWay.State.memoryCode k) m).length ≤ size k) ∧
    (∀ k (m : Sim.Memory (shape k)), (word (simMemoryCode k) m).length ≤ size k) := by
  refine ⟨fun k => (mailCode k).width + (FourWay.State.memoryCode k).width +
    (simMemoryCode k).width, ?_, fun k m => ?_, fun k m => ?_, fun k m => ?_⟩
  · exact FourWay.ppt_bound (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' width_mailCode FourWay.State.width_memoryCode)
      width_simMemoryCode)
  · rw [mail_length k m]; dsimp only; omega
  · rw [FourWay.State.memory_length k m]; dsimp only; omega
  · rw [simMemory_length k m]; dsimp only; omega

end QromOT.BatchOT.Grouped.Lattice.Certified
