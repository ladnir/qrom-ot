import QromOT.Efficiency.Execution.PartyUniformTagged

/-! # Uniform normalization of the actual OT party presentation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedPartyUniform

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedSetupWords

theorem valid_const {X : Type} (c : BitCode X) : HasValidation (fun _ => c) := by
  let : Finite X := Finite.of_injective c.enc c.enc.injective
  exact (inCode_poly (word c)).comp (ComputableInPolyTime.snd _ _)

/-- Compute validity for the option constructor, including the zero padding
of the empty alternative. -/
theorem valid_option {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    (h : HasValidation c) (w : HasWidth c) :
    HasValidation (fun k => CertifiedNetworkCodecs.option (c k)) := by
  unfold CertifiedNetworkCodecs.option
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const BitCode.unit
  · exact h
  · exact ComputableInPolyTime.const 0
  · exact w

theorem width_option {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (h : HasWidth c) :
    HasWidth (fun k => CertifiedNetworkCodecs.option (c k)) := by
  unfold HasWidth
  simp only [option_width]
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) h

variable (F : ℕ → Params) (D : ∀ k, Fields (F k))

abbrev Count := ComputableInPolyTime (fun k => (F k).n) encUnary encUnary
abbrev MessageWidth := HasWidth (fun k => (D k).message)
abbrev MessageValidation := HasValidation (fun k => (D k).message)

theorem width_batchInput (wn : Count F) (wm : MessageWidth F D) :
    HasWidth (fun k => batchInput (F k) (D k)) := by
  unfold batchInput
  apply width_tagged
  intro i
  fin_cases i
  · exact width_pi (width_pi wm (ComputableInPolyTime.const 2)) wn
  · exact width_pi (ComputableInPolyTime.const 1) wn
  · exact ComputableInPolyTime.const 0

theorem valid_batchInput (wn : Count F) (wm : MessageWidth F D) (vm : MessageValidation F D) :
    HasValidation (fun k => batchInput (F k) (D k)) := by
  unfold batchInput
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_pi (valid_pi vm wm (ComputableInPolyTime.const 2))
      (width_pi wm (ComputableInPolyTime.const 2)) wn
  · exact valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1) wn
  · exact valid_const BitCode.unit
  · exact width_pi (width_pi wm (ComputableInPolyTime.const 2)) wn
  · exact width_pi (ComputableInPolyTime.const 1) wn
  · exact ComputableInPolyTime.const 0

theorem valid_partyRequest (wn : Count F) (wm : MessageWidth F D) (vm : MessageValidation F D) :
    HasValidation (fun k => partyRequest (F k) (D k)) :=
  valid_prod (valid_const partyIndex) (valid_batchInput F D wn wm vm) (ComputableInPolyTime.const 1)

theorem valid_partyReply (wn : Count F) (wm : MessageWidth F D) (vm : MessageValidation F D) :
    HasValidation (fun k => partyReply (F k) (D k)) := by
  unfold partyReply
  have ho := width_pi wm wn
  apply valid_option
  · apply valid_transfer
    exact valid_option (valid_pi vm wm wn) ho
  · exact width_option ho

/-- The request default has the party-zero bit, the public poll tag, and
canonical zero padding. -/
def queryPrefix : List Bool :=
  word partyIndex 0 ++ tagWord (2 : Fin 3)

theorem partyRequest_default (k : ℕ) :
    word (partyRequest (F k) (D k)) (0,.query) =
      queryPrefix ++ List.replicate ((batchInput (F k) (D k)).width - BitCode.tagWidth 3) false := by
  unfold partyRequest batchInput
  rw [word_prod]
  change (word partyIndex 0 ++ word (BitCode.tagged _) ⟨(2 : Fin 3), ()⟩) = _
  erw [word_tagged_single _ (2 : Fin 3) ()]
  simp [queryPrefix,word, BitCode.taggedBy_width]
  change _ - 0 = _
  exact Nat.sub_zero _

theorem defaultRequest_ppt (wn : Count F) (wm : MessageWidth F D) :
    ComputableInPolyTime (fun k => word (partyRequest (F k) (D k)) (0,.query)) encUnary encBits := by
  have hw : HasWidth (fun k => batchInput (F k) (D k)) := width_batchInput F D wn wm
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const queryPrefix)
    ((ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub' hw (ComputableInPolyTime.const (BitCode.tagWidth 3))))).of_enc_eq
      (fun k => congrArg encBits (partyRequest_default F D k))

theorem option_none_word {X : Type} (c : BitCode X) :
    word (CertifiedNetworkCodecs.option c) none = List.replicate (1+c.width) false := by
  unfold CertifiedNetworkCodecs.option
  change word (BitCode.tagged _) ⟨(0 : Fin 2), ()⟩ = _
  erw [word_tagged_single _ (0 : Fin 2) ()]
  simp [word, tagWord, BitCode.natBits, show BitCode.tagWidth 2 = 1 from rfl]
  -- The maximal branch is the populated alternative.
  have h := option_width c
  simp only [CertifiedNetworkCodecs.option, BitCode.transfer_width, BitCode.taggedBy_width] at h
  change 1 + _ = 1 + _ at h
  have hs := Nat.add_left_cancel h
  rw [hs]
  simp [List.replicate_succ, Nat.add_comm]

theorem defaultReply_ppt (wn : Count F) (wm : MessageWidth F D) :
    ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits := by
  have hw : ComputableInPolyTime (fun k => 2 + (F k).n * (D k).message.width) encUnary encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) (ComputableInPolyTime.unary_mul' wn wm)
  apply ((ComputableInPolyTime.bitsReplicate false).comp hw).of_enc_eq
  intro k
  have he := partyReply_width (F k) (D k)
  unfold partyReply at he ⊢
  rw [option_none_word, option_width] at *
  simp_all [BitCode.transfer_width, output]

set_option maxHeartbeats 1000000 in
theorem uniformNormalization (wn : Count F) (wm : MessageWidth F D) (vm : MessageValidation F D) :
    (partyWords F D).UniformNormalization := by
  have forget : ComputableInPolyTime (fun x : ℕ × (Unit × List Bool) => (x.1,x.2.2))
      (DepWordInterface.normInput Unit) encSizedWord :=
    (ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hq := normalize_ppt (fun k => partyRequest (F k) (D k)) (fun _ => (0,.query))
    (valid_partyRequest F D wn wm vm) (defaultRequest_ppt F D wn wm)
  have hr := normalize_ppt (fun k => partyReply (F k) (D k)) (fun _ => none)
    (valid_partyReply F D wn wm vm) (defaultReply_ppt F D wn wm)
  refine ⟨?_,?_⟩
  · change ComputableInPolyTime
      (fun x : ℕ × (Unit × List Bool) =>
        word (partyRequest (F x.1) (D x.1))
          (readWord (partyRequest (F x.1) (D x.1)) (0,.query) x.2.2))
      (DepWordInterface.normInput Unit) encBits
    have h := hq.comp forget
    simpa only [Function.comp_def] using h
  · change ComputableInPolyTime
      (fun x : ℕ × (Unit × List Bool) =>
        word (partyReply (F x.1) (D x.1)) (readWord (partyReply (F x.1) (D x.1)) none x.2.2))
      (DepWordInterface.normInput Unit) encBits
    have h := hr.comp forget
    simpa only [Function.comp_def] using h

end QromOT.BatchOT.Global.CertifiedPartyUniform
