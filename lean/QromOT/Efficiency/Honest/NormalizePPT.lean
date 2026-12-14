import QromOT.Efficiency.Honest.Normalize

/-! Total normalization of the installed real protocol word codec. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform
open HonestQPTInit (senderBlank senderBlankWidth receiverBlank receiverBlankWidth
  senderBlank_zero receiverBlank_zero fallbackState word_initialSender word_initialBoth)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderBlank_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => senderBlank (F k) (D k)) encUnary encBits := by
  have hw : ComputableInPolyTime (fun k => senderBlankWidth (F k) (D k)) encUnary encUnary :=
    unary_add' (CertifiedPartyUniform.width_option (pairs_width h)) (unary_add' (replyState_width h)
      (unary_add' (ComputableInPolyTime.const 1) (unary_add' (realReply_width h) (realReply_width h))))
  exact ((bitsReplicate false).comp hw).of_enc_eq
    (fun k => congrArg encBits (senderBlank_zero (F k) (D k)))

theorem receiverBlank_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => receiverBlank (F k) (D k)) encUnary encBits := by
  have hw : ComputableInPolyTime (fun k => receiverBlankWidth (F k) (D k)) encUnary encUnary :=
    unary_add' (CertifiedPartyUniform.width_option (choices_width h)) (phase_width h)
  exact ((bitsReplicate false).comp hw).of_enc_eq
    (fun k => congrArg encBits (receiverBlank_zero (F k) (D k)))

theorem valid_codeAt (w : FieldWidths F D T) (v : FieldValidity F D T) (C : Finset (Fin 2)) :
    HasValidation (fun k => codeAt (F k) (T k) (D k) C) := by
  by_cases h : C = {1}
  · simp only [codeAt,dite_eq_left h]
    exact valid_transfer _ _ (valid_sender w v)
  · simp only [codeAt,dite_eq_right h]
    exact valid_transfer _ _ (valid_local w v)

set_option maxHeartbeats 1600000 in
theorem defaultWord_ppt (w : FieldWidths F D T) (C : Finset (Fin 2))
    (s : ∀ k, SendCoins (F k)) (r : ∀ k, RecvCoins (F k))
    (hs : ComputableInPolyTime (fun k => word (sendCoins (F k) (T k)) (s k)) encUnary encBits)
    (hr : ComputableInPolyTime (fun k => word (recvCoins (F k) (T k) (D k)) (r k)) encUnary encBits) :
    ComputableInPolyTime (fun k => word (codeAt (F k) (T k) (D k) C) (fallbackState C (s k) (r k)))
      encUnary encBits := by
  by_cases h : C = {1}
  · apply (bitsAppend hs (senderBlank_ppt w)).of_enc_eq
    intro k
    congr 1
    simp only [codeAt,dite_eq_left h,fallbackState]
    change word (sender (F k) (T k) (D k))
      (cast (ite_eq_left h) (cast (ite_eq_left h).symm (HonestQPTInit.initialSender (s k)))) = _
    rw [cast_cast]
    exact word_initialSender (D k) (T k) (s k)
  · apply (bitsAppend (bitsAppend hs (senderBlank_ppt w)) (bitsAppend hr (receiverBlank_ppt w))).of_enc_eq
    intro k
    congr 1
    simp only [codeAt,dite_eq_right h,fallbackState]
    change word (localState (F k) (T k) (D k))
      (cast (ite_eq_right h) (cast (ite_eq_right h).symm (HonestQPTInit.initialBoth (r k) (s k)))) = _
    rw [cast_cast]
    exact word_initialBoth (D k) (T k) (r k) (s k)

/-- Normalize under the actual state codec. Every output is a native state word,
including on malformed input, with the full input scan charged. -/
theorem normalizeState_ppt (w : FieldWidths F D T) (v : FieldValidity F D T) (C : Finset (Fin 2))
    (s : ∀ k, SendCoins (F k)) (r : ∀ k, RecvCoins (F k))
    (hs : ComputableInPolyTime (fun k => word (sendCoins (F k) (T k)) (s k)) encUnary encBits)
    (hr : ComputableInPolyTime (fun k => word (recvCoins (F k) (T k) (D k)) (r k)) encUnary encBits) :
    ComputableInPolyTime (fun x : SizedWord =>
      let c := wordCodec (codeAt (F x.1) (T x.1) (D x.1) C) (fallbackState C (s x.1) (r x.1))
      c.enc (c.decode x.2)) encSizedWord encBits :=
  normalize_ppt (fun k => codeAt (F k) (T k) (D k) C) (fun k => fallbackState C (s k) (r k))
    (valid_codeAt w v C) (defaultWord_ppt w C s r hs hr)

end QromOT.BatchOT.Global.HonestQPTFrame
