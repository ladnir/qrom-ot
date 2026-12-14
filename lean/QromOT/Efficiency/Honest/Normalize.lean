import QromOT.Efficiency.Honest.Output
import QromOT.Efficiency.Simulator.Validity

/-! Structural validation and total normalization of the real state words. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

structure FieldValidity (F : ℕ → Params) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) : Prop where
  label : HasValidation (fun k => (F k).labCode)
  odd : HasValidation (fun k => (T k).odd)
  encryption : HasValidation (fun k => (T k).encryption)
  keygen : HasValidation (fun k => (T k).keygen)
  salt : HasValidation (fun k => (F k).saltCode)
  outSalt : HasValidation (fun k => (F k).outSaltCode)
  outSeed : HasValidation (fun k => (D k).outSeed)
  offset : HasValidation (fun k => (F k).offsetCode)
  rowCt : HasValidation (fun k => (F k).rowCtCode)
  key : HasValidation (fun k => (F k).keyCode)
  pad : HasValidation (fun k => (F k).padCode)
  seed : HasValidation (fun k => (F k).seedCode)
  message : HasValidation (fun k => (D k).message)

theorem valid_sendTape (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => sendCoins (F k) (T k)) := by
  apply valid_transfer
  have vlab : HasValidation (fun k => rows (F k) (F k).labCode) :=
    valid_transfer _ _ (valid_pi v.label w.label w.rows)
  have venc : HasValidation (fun k => rows (F k) (T k).encryption) :=
    valid_transfer _ _ (valid_pi v.encryption w.encryption w.rows)
  exact valid_prod vlab (valid_prod v.odd (valid_prod v.salt
    (valid_prod v.offset (valid_prod v.offset (valid_prod venc v.outSalt
      (width_pi w.encryption w.rows)) w.offset) w.offset) w.salt) w.odd)
    (width_pi w.label w.rows)

theorem valid_recvTape (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => recvCoins (F k) (T k) (D k)) := by
  apply valid_transfer
  have vb : HasValidation (fun k => rows (F k) zmod2Code) :=
    valid_transfer _ _ (valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1) w.rows)
  have vkey : HasValidation (fun k => rows (F k) (T k).keygen) :=
    valid_transfer _ _ (valid_pi v.keygen w.keygen w.rows)
  have vpad : HasValidation (fun k => rows (F k) (F k).padCode) :=
    valid_transfer _ _ (valid_pi v.pad w.pad w.rows)
  exact valid_prod vb (valid_prod vkey (valid_prod vpad (valid_prod vpad
    (valid_prod v.seed v.outSeed w.seed) (width_pi w.pad w.rows)) (width_pi w.pad w.rows))
    (width_pi w.keygen w.rows)) (width_pi (ComputableInPolyTime.const 1) w.rows)

theorem valid_packet (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => packetCode (F k)) := by
  have vct : HasValidation (fun k => rows (F k) (F k).rowCtCode) :=
    valid_transfer _ _ (valid_pi v.rowCt w.rowCt w.rows)
  exact valid_prod v.salt (valid_prod v.offset (valid_prod v.offset vct w.offset) w.offset) w.salt

theorem valid_flight1 (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => flight1Code (F k)) :=
  valid_transfer _ _ (valid_pi (valid_prod v.key (valid_pi v.pad w.pad
    (ComputableInPolyTime.const 2)) w.key)
    (width_prod w.key (width_pi w.pad (ComputableInPolyTime.const 2))) w.rows)

theorem valid_flight4 (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => flight4 (F k) (D k)) := by
  apply valid_prod (valid_packet w v) _ (packet_width w)
  apply valid_transfer
  exact valid_pi (valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 2) w.checks

theorem valid_message (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => message (F k) (D k)) := by
  unfold message
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_flight1 w v
  · exact valid_flight4 w v
  · exact valid_prod v.outSeed (valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1) w.n) w.outSeed
  · exact valid_prod v.outSalt (valid_pi (valid_pi v.message w.message (ComputableInPolyTime.const 2))
      (width_pi w.message (ComputableInPolyTime.const 2)) w.n) w.outSalt
  · exact flight1_width w
  · exact flight4_width w
  · exact width_prod w.outSeed (choices_width w)
  · exact width_prod w.outSalt (pairs_width w)

theorem valid_sender (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => sender (F k) (T k) (D k)) := by
  apply valid_transfer
  have vp := CertifiedPartyUniform.valid_option
    (valid_pi (valid_pi v.message w.message (ComputableInPolyTime.const 2))
      (width_pi w.message (ComputableInPolyTime.const 2)) w.n) (pairs_width w)
  have vr := CertifiedPartyUniform.valid_option (valid_prod (valid_flight4 w v) v.label (flight4_width w))
    (width_prod (flight4_width w) w.label)
  have vm := CertifiedPartyUniform.valid_option (valid_message w v) (message_width w)
  exact valid_prod (valid_sendTape w v) (valid_prod vp
    (valid_prod vr (valid_prod (valid_const BitCode.bool) (valid_prod vm vm (realReply_width w))
      (ComputableInPolyTime.const 1)) (replyState_width w))
    (CertifiedPartyUniform.width_option (pairs_width w))) (sendTape_width w)

theorem valid_phase (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => receiverPhase (F k) (D k)) := by
  unfold receiverPhase
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const BitCode.unit
  · apply valid_transfer
    exact SimQPT.valid_bits w.digest
  · apply valid_transfer
    exact valid_pi v.label w.label w.rows
  · apply valid_transfer
    exact CertifiedPartyUniform.valid_option (valid_pi v.message w.message w.n) (width_pi w.message w.n)
  · exact ComputableInPolyTime.const 0
  · exact w.digest
  · exact width_pi w.label w.rows
  · exact CertifiedPartyUniform.width_option (width_pi w.message w.n)

theorem valid_local (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => localState (F k) (T k) (D k)) := by
  apply valid_transfer
  exact valid_prod (valid_sender w v) (valid_prod (valid_recvTape w v)
    (valid_prod (CertifiedPartyUniform.valid_option
      (valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1) w.n) (choices_width w))
      (valid_phase w v) (CertifiedPartyUniform.width_option (choices_width w))) (recvTape_width w))
    (sender_width w)

end QromOT.BatchOT.Global.HonestQPTFrame
