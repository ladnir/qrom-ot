import QromOT.Grouped.Certified.Honest.StateAux.Phase

/-! # X3s1: the code of the simulator stage

`Sim.Stage (shape k)` is a tagged sum with the tag order `start, check, deliver, done` (two tag
bits). Every payload is padded with zeros to the widest one, so every stage has the same width
`(stage k).width = 2 + stagePayload k` (`stage_width`):

* `start`, `done`: no payload; the word of `start` is all zeros (`stage_start`);
* `check d`: the digest `d` in `bvCode (digestSize k)` (as the honest `Phase.checking`);
* `deliver x δ`: the labels `x : G × I → L` group by group (`deliverLabels`: `n k` groups of
  two labels, the curried order of `G × I`), then `δ` (`label k` bits).

Every payload code is full, so validation is the tagged validator. `stage_tag` and
`stage_payload` read the tag and the payload of any stage word.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open HonestQPTFrame (slice)
open Wire (Full full_prod full_transfer full_pi full_bits valid_of_full width_bits)
open State (uniform_full)

/-! ## The `deliver` payload -/

/-- The extracted labels `x : G × I → L`, group by group (`n k` groups of two labels). -/
def deliverLabels (k : ℕ) : BitCode ((shape k).G × (shape k).I → (batch k).L) :=
  (((bitsCode (label k)).pi 2).pi (n k)).transfer (Equiv.curry _ _ _)

/-- The `deliver` payload: the labels `x`, then the label difference `δ`. -/
def deliverCode (k : ℕ) : BitCode (((shape k).G × (shape k).I → (batch k).L) × (batch k).L) :=
  (deliverLabels k).prod (bitsCode (label k))

theorem width_deliverLabels : HasWidth deliverLabels :=
  width_pi (width_pi (width_bits label_ppt) (const 2)) n_ppt

theorem full_deliverLabels (k : ℕ) : Full (deliverLabels k) :=
  full_transfer _ (full_pi (full_pi (full_bits _) _) _)

theorem uniform_deliverCode : UniformCode deliverCode :=
  uniform_full (width_prod width_deliverLabels (width_bits label_ppt))
    fun k => full_prod (full_deliverLabels k) (full_bits _)

/-! ## Stages -/

/-- Payload types of `start`, `check`, `deliver`, `done`. -/
def StageField (k : ℕ) : Fin 4 → Type :=
  ![Unit, BitVec (batch k).wb, ((shape k).G × (shape k).I → (batch k).L) × (batch k).L, Unit]

def stageEquiv (k : ℕ) : Sim.Stage (shape k) ≃ Σ i, StageField k i where
  toFun
    | .start => ⟨0, ()⟩
    | .check d => ⟨1, d⟩
    | .deliver x δ => ⟨2, (x, δ)⟩
    | .done => ⟨3, ()⟩
  invFun := fun ⟨i, x⟩ => Fin.cases
    (motive := fun i => StageField k i → Sim.Stage (shape k)) (fun _ => .start)
    (Fin.cases Sim.Stage.check (Fin.cases (fun p => Sim.Stage.deliver p.1 p.2)
      (Fin.cases (fun _ => .done) (fun i => nomatch i)))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

/-- The tag of a stage. -/
def stageIndex {k : ℕ} (s : Sim.Stage (shape k)) : Fin 4 := (stageEquiv k s).1

def stageFields (k : ℕ) : (i : Fin 4) → BitCode (StageField k i) :=
  Fin.cases BitCode.unit (Fin.cases (bvCode (digestSize k))
    (Fin.cases (deliverCode k) (Fin.cases BitCode.unit (fun i => nomatch i))))

/-- **The stage code.** -/
def stage (k : ℕ) : BitCode (Sim.Stage (shape k)) :=
  (BitCode.tagged (stageFields k)).transfer (stageEquiv k)

theorem uniform_stageFields (i : Fin 4) : UniformCode (fun k => stageFields k i) := by
  fin_cases i
  · exact UniformCode.ofConst BitCode.unit
  · exact uniform_full digestSize_ppt fun _ => bvCode_full _
  · exact uniform_deliverCode
  · exact UniformCode.ofConst BitCode.unit

theorem uniform_stage : UniformCode stage :=
  (UniformCode.tagged uniform_stageFields).transfer stageEquiv

theorem width_stage : HasWidth stage := uniform_stage.width
theorem valid_stage : HasValidation stage := uniform_stage.valid

/-- The common payload width (the widest payload). -/
abbrev stagePayload (k : ℕ) : ℕ := maxWidth (fun k => stageFields k) k

theorem stage_width (k : ℕ) : (stage k).width = 2 + stagePayload k := by
  change BitCode.tagWidth 4 + _ = _
  rfl

theorem stageFields_width_le (k : ℕ) (i : Fin 4) : (stageFields k i).width ≤ stagePayload k :=
  BitCode.le_supWidth (Equiv.refl (Fin 4)) (stageFields k) i

/-- The word of a stage: two tag bits, the payload, zero padding. -/
theorem stage_word (k : ℕ) (s : Sim.Stage (shape k)) :
    word (stage k) s = tagWord (stageIndex s) ++ word (stageFields k _) (stageEquiv k s).2 ++
      List.replicate (stagePayload k - (stageFields k (stageIndex s)).width) false :=
  word_tagged (A := fun k => stageFields k) k _ _

theorem stage_tag (k : ℕ) (s : Sim.Stage (shape k)) :
    slice (word (stage k) s) 0 2 = tagWord (stageIndex s) := by
  rw [stage_word, List.append_assoc]
  simp only [slice, List.drop_zero]
  exact List.take_left' (State.tagWord_length _)

theorem stage_payload (k : ℕ) (s : Sim.Stage (shape k)) :
    slice (word (stage k) s) 2 (stageFields k (stageIndex s)).width =
      word (stageFields k _) (stageEquiv k s).2 := by
  rw [stage_word, List.append_assoc]
  simp only [slice]
  rw [List.drop_left' (State.tagWord_length _)]
  exact List.take_left' (length_word _ _)

/-- The `start` stage is the all-zero word. -/
theorem stage_start (k : ℕ) : word (stage k) .start = List.replicate (stage k).width false := by
  have h : (stage k).enc .start = fun _ => false := by
    unfold stage
    rw [BitCode.transfer_enc]
    exact HonestQPTState.tag_zero (n := 4) (by decide) (stageFields k)
      (show StageField k 0 from ()) rfl
  change List.ofFn ((stage k).enc .start) = _
  rw [h]
  simp

/-- The initial stage `start`; its word is computable from the parameter. -/
def stageDefault : DefaultWord stage :=
  ⟨fun _ => .start, (Wire.zeros_ppt width_stage).of_enc_eq
    fun k => congrArg encBits (stage_start k)⟩

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
