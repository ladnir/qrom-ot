import QromOT.Grouped.Certified.Honest.StateAux.Phase
import QromOT.Grouped.Certified.Honest.StateAux.TapeSlots

/-! # X2s: the word code of the honest machines' memory

`memoryCode k : BitCode (shape k).Memory` lays out the nine fields of `Shape.Memory` side by
side in structure order (`memory_word`):

`r` (receiver tape), `s` (sender tape), `choice : Option Choice`, `pairs : Option Pairs`,
`phase`, `delta : Option L`, `sent : Bool` (one bit), `fromSender`, `fromReceiver`
(`Option Message`, the W2b real-network reply code `Wire.realReply`).

Every field has a fixed width, so every memory has the same width (`length_word`). Options use
the binary presence-tag code `CertifiedNetworkCodecs.option` (`none` is all zeros).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.State
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open Wire (fields)

/-! ## Field codes -/

/-- `choice : Option Choice`. -/
def memChoice (k : ℕ) : BitCode (Option (batch k).Choice) := option (choice (batch k))
/-- `pairs : Option Pairs`. -/
def memPairs (k : ℕ) : BitCode (Option (batch k).Pairs) := option (pairs (batch k) (fields k))
/-- `delta : Option L`. -/
def memDelta (k : ℕ) : BitCode (Option (batch k).L) := option (bitsCode (label k))
/-- `sent : Bool`. -/
abbrev memSent (_ : ℕ) : BitCode Bool := BitCode.bool
/-- `fromSender`, `fromReceiver : Option Message`. -/
abbrev memMail (k : ℕ) : BitCode (Option (shape k).Message) := Wire.realReply k

theorem uniform_choice : UniformCode (fun k => choice (batch k)) :=
  (UniformCode.ofConst zmod2Code).pi n_ppt
theorem uniform_pairs : UniformCode (fun k => pairs (batch k) (fields k)) :=
  ((UniformCode.mk Wire.width_plain Wire.valid_plain).pi (const 2)).pi n_ppt
theorem uniform_label : UniformCode (fun k => bitsCode (label k)) :=
  uniform_full (Wire.width_bits label_ppt) fun _ => Wire.full_bits _

theorem uniform_memChoice : UniformCode memChoice := uniform_choice.option
theorem uniform_memPairs : UniformCode memPairs := uniform_pairs.option
theorem uniform_memDelta : UniformCode memDelta := uniform_label.option
theorem uniform_memSent : UniformCode memSent := UniformCode.ofConst BitCode.bool
theorem uniform_memMail : UniformCode memMail := ⟨Wire.width_realReply, Wire.valid_realReply⟩

/-! ## The memory code -/

/-- The memory as a tuple. -/
abbrev MemoryTuple (k : ℕ) :=
  (shape k).Receiver × (shape k).Sender × Option (batch k).Choice × Option (batch k).Pairs ×
    Phase (batch k) × Option (batch k).L × Bool × Option (shape k).Message ×
    Option (shape k).Message

def memoryEquiv (k : ℕ) : (shape k).Memory ≃ MemoryTuple k where
  toFun m := (m.r, m.s, m.choice, m.pairs, m.phase, m.delta, m.sent, m.fromSender, m.fromReceiver)
  invFun m := ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1,
    m.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The nine field codes side by side. -/
def memoryTuple (k : ℕ) : BitCode (MemoryTuple k) :=
  (receiver k).prod ((sender k).prod ((memChoice k).prod ((memPairs k).prod ((phase k).prod
    ((memDelta k).prod ((memSent k).prod ((memMail k).prod (memMail k))))))))

/-- **The memory code.** -/
def memoryCode (k : ℕ) : BitCode (shape k).Memory := (memoryTuple k).transfer (memoryEquiv k)

theorem uniform_memoryTuple : UniformCode memoryTuple :=
  uniform_receiver.prod (uniform_sender.prod (uniform_memChoice.prod (uniform_memPairs.prod
    (uniform_phase.prod (uniform_memDelta.prod (uniform_memSent.prod
      (uniform_memMail.prod uniform_memMail)))))))

theorem uniform_memoryCode : UniformCode memoryCode := uniform_memoryTuple.transfer memoryEquiv

theorem width_memoryCode : HasWidth memoryCode := uniform_memoryCode.width
theorem valid_memoryCode : HasValidation memoryCode := uniform_memoryCode.valid

theorem word_bool (b : Bool) : word BitCode.bool b = [b] := by cases b <;> rfl

/-- The memory word is the nine field words side by side. -/
theorem memory_word (k : ℕ) (m : (shape k).Memory) :
    word (memoryCode k) m =
      word (receiver k) m.r ++ word (sender k) m.s ++ word (memChoice k) m.choice ++
        word (memPairs k) m.pairs ++ word (phase k) m.phase ++ word (memDelta k) m.delta ++
        [m.sent] ++ word (memMail k) m.fromSender ++ word (memMail k) m.fromReceiver := by
  rw [memoryCode, Wire.word_transfer, memoryTuple]
  simp only [CertifiedPartyUniform.word_prod, memSent, word_bool, List.append_assoc]
  rfl

/-- Every memory word has the fixed width of the code (growth `0`). -/
theorem memory_length (k : ℕ) (m : (shape k).Memory) :
    (word (memoryCode k) m).length = (memoryCode k).width := length_word _ _

theorem memoryCode_width (k : ℕ) : (memoryCode k).width =
    (receiver k).width + ((sender k).width + ((memChoice k).width + ((memPairs k).width +
      ((phase k).width + ((memDelta k).width + (1 + ((memMail k).width +
        (memMail k).width))))))) := rfl

/-! ## The default memory -/

/-- The memory with zero tapes and the initial values of every other field (no inputs,
phase `start`, no `delta`, nothing sent, empty mailboxes). Its word is computable from `k`. -/
def memoryDefault : DefaultWord memoryCode :=
  (receiverDefault.prod (senderDefault.prod ((DefaultWord.none uniform_choice.width).prod
    ((DefaultWord.none uniform_pairs.width).prod (phaseDefault.prod
      ((DefaultWord.none uniform_label.width).prod ((DefaultWord.ofConst BitCode.bool false).prod
        ((DefaultWord.none Wire.width_message).prod
          (DefaultWord.none Wire.width_message))))))))).transfer memoryEquiv

theorem memoryDefault_val (k : ℕ) :
    memoryDefault.val k = { r := receiverDefault.val k, s := senderDefault.val k } := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
