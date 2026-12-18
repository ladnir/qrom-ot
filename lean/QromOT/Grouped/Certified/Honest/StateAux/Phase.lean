import QromOT.Grouped.Certified.Honest.StateAux.Tapes
import QromOT.Grouped.Certified.Codes.Answer

/-! # X2s: the code of the receiver phase

`Phase (batch k)` is a tagged sum with the tag order `start, checking, waiting, done` (two tag
bits). Every payload is padded with zeros to the widest one, so every phase has the same
width `(phase k).width = 2 + phasePayload k`:

* `start`: no payload; its word is all zeros (`phase_start`);
* `checking d`: the digest `d` in `bvCode (digestSize k)` (the `first` answer code);
* `waiting x`: `rawRows k` labels;
* `done v`: `v : OTOutput _` as a present bit and the outputs (`otOutput`; the inner code of
  the binary party reply, `partyReply_some`).

`phase_tag` and `phase_payload` read the tag and the payload of any phase word.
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
open HonestQPTFrame (slice)
open Wire (Full full_prod full_transfer full_pi full_bits valid_of_full fields)

/-! ## Outputs -/

def otOutputEquiv (X : Type) : OTOutput X ≃ Option X where
  toFun | .aborted => none | .delivered x => some x
  invFun | none => .aborted | some x => .delivered x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- An OT result: a presence bit and the outputs. -/
def otOutput (k : ℕ) : BitCode (OTOutput (batch k).Output) :=
  (option (output (batch k) (fields k))).transfer (otOutputEquiv _)

theorem uniform_output : UniformCode (fun k => output (batch k) (fields k)) :=
  ⟨width_pi Wire.width_plain n_ppt, valid_pi Wire.valid_plain Wire.width_plain n_ppt⟩

theorem uniform_otOutput : UniformCode otOutput :=
  uniform_output.option.transfer _

/-- The party reply `some v` is a presence bit followed by the result code of `v`. -/
theorem partyReply_some (k : ℕ) (v : OTOutput (batch k).Output) :
    word (partyReply (batch k) (fields k)) (some v) = true :: word (otOutput k) v := by
  have h : word (partyReply (batch k) (fields k)) (some v) =
      HonestQPTFrame.tag [true] (word (otOutput k) v) (partyReply (batch k) (fields k)).width := by
    unfold partyReply
    rw [HonestQPTFrame.word_some]
    congr 2
  rw [h, HonestQPTFrame.tag, length_word]
  have hw : (partyReply (batch k) (fields k)).width = 1 + (otOutput k).width := by
    unfold partyReply
    rw [option_width]
    rfl
  rw [hw]
  simp

/-! ## Phases -/

/-- Payload types of `start`, `checking`, `waiting`, `done`. -/
def PhaseField (k : ℕ) : Fin 4 → Type :=
  ![Unit, BitVec (batch k).wb, (batch k).Row → (batch k).L, OTOutput (batch k).Output]

def phaseEquiv (k : ℕ) : Phase (batch k) ≃ Σ i, PhaseField k i where
  toFun
    | .start => ⟨0, ()⟩
    | .checking d => ⟨1, d⟩
    | .waiting x => ⟨2, x⟩
    | .done v => ⟨3, v⟩
  invFun := fun ⟨i, x⟩ => Fin.cases
    (motive := fun i => PhaseField k i → Phase (batch k)) (fun _ => .start)
    (Fin.cases Phase.checking (Fin.cases Phase.waiting (Fin.cases Phase.done
      (fun i => nomatch i)))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

/-- The tag of a phase. -/
def phaseIndex {k : ℕ} (p : Phase (batch k)) : Fin 4 := (phaseEquiv k p).1

def phaseFields (k : ℕ) : (i : Fin 4) → BitCode (PhaseField k i) :=
  Fin.cases BitCode.unit (Fin.cases (bvCode (digestSize k))
    (Fin.cases ((bitsCode (label k)).pi (rawRows k)) (Fin.cases (otOutput k)
      (fun i => nomatch i))))

/-- **The phase code.** -/
def phase (k : ℕ) : BitCode (Phase (batch k)) :=
  (BitCode.tagged (phaseFields k)).transfer (phaseEquiv k)

theorem uniform_phaseFields (i : Fin 4) : UniformCode (fun k => phaseFields k i) := by
  fin_cases i
  · exact UniformCode.ofConst BitCode.unit
  · exact uniform_full digestSize_ppt fun _ => bvCode_full _
  · exact uniform_full (width_pi (Wire.width_bits label_ppt) rawRows_ppt)
      fun _ => full_pi (full_bits _) _
  · exact uniform_otOutput

theorem uniform_phase : UniformCode phase :=
  (UniformCode.tagged uniform_phaseFields).transfer phaseEquiv

theorem width_phase : HasWidth phase := uniform_phase.width
theorem valid_phase : HasValidation phase := uniform_phase.valid

/-- The common payload width (the widest payload). -/
abbrev phasePayload (k : ℕ) : ℕ := maxWidth (fun k => phaseFields k) k

theorem phase_width (k : ℕ) : (phase k).width = 2 + phasePayload k := by
  change BitCode.tagWidth 4 + _ = _
  rfl

theorem phaseFields_width_le (k : ℕ) (i : Fin 4) : (phaseFields k i).width ≤ phasePayload k :=
  BitCode.le_supWidth (Equiv.refl (Fin 4)) (phaseFields k) i

/-- The word of a phase: two tag bits, the payload, zero padding. -/
theorem phase_word (k : ℕ) (p : Phase (batch k)) :
    word (phase k) p = tagWord (phaseIndex p) ++ word (phaseFields k _) (phaseEquiv k p).2 ++
      List.replicate (phasePayload k - (phaseFields k (phaseIndex p)).width) false :=
  word_tagged (A := fun k => phaseFields k) k _ _

theorem tagWord_length (i : Fin 4) : (tagWord i).length = 2 := List.length_ofFn

theorem tagged_tag (k : ℕ) (i : Fin 4) (x : PhaseField k i) :
    slice (word (BitCode.tagged (phaseFields k)) ⟨i, x⟩) 0 2 = tagWord i := by
  rw [word_tagged_single, List.append_assoc]
  simp only [slice, List.drop_zero]
  exact List.take_left' (tagWord_length i)

theorem tagged_payload (k : ℕ) (i : Fin 4) (x : PhaseField k i) :
    slice (word (BitCode.tagged (phaseFields k)) ⟨i, x⟩) 2 (phaseFields k i).width =
      word (phaseFields k i) x := by
  rw [word_tagged_single, List.append_assoc]
  simp only [slice]
  rw [List.drop_left' (tagWord_length i)]
  exact List.take_left' (length_word _ _)

theorem phase_tag (k : ℕ) (p : Phase (batch k)) :
    slice (word (phase k) p) 0 2 = tagWord (phaseIndex p) :=
  tagged_tag k _ (phaseEquiv k p).2

theorem phase_payload (k : ℕ) (p : Phase (batch k)) :
    slice (word (phase k) p) 2 (phaseFields k (phaseIndex p)).width =
      word (phaseFields k _) (phaseEquiv k p).2 :=
  tagged_payload k _ (phaseEquiv k p).2

theorem phase_start (k : ℕ) : word (phase k) .start = List.replicate (phase k).width false := by
  have h : (phase k).enc .start = fun _ => false := by
    unfold phase
    rw [BitCode.transfer_enc]
    exact HonestQPTState.tag_zero (n := 4) (by decide) (phaseFields k)
      (show PhaseField k 0 from ()) rfl
  change List.ofFn ((phase k).enc .start) = _
  rw [h]
  simp

/-- The initial phase word is computable from the parameter. -/
def phaseDefault : DefaultWord phase :=
  ⟨fun _ => .start, (Wire.zeros_ppt width_phase).of_enc_eq
    fun k => congrArg encBits (phase_start k)⟩

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
