import QromOT.Efficiency.Honest.FrameDispatch
import QromOT.Efficiency.Execution.PartyUniform

/-! Uniform sizing of the state frame used by the real activation dispatch. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

structure FieldWidths (F : ℕ → Params) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) : Prop where
  rows : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary
  checks : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary
  n : ComputableInPolyTime (fun k => (F k).n) encUnary encUnary
  digest : ComputableInPolyTime (fun k => (F k).wb) encUnary encUnary
  label : HasWidth (fun k => (F k).labCode)
  odd : HasWidth (fun k => (T k).odd)
  encryption : HasWidth (fun k => (T k).encryption)
  keygen : HasWidth (fun k => (T k).keygen)
  salt : HasWidth (fun k => (F k).saltCode)
  outSalt : HasWidth (fun k => (F k).outSaltCode)
  outSeed : HasWidth (fun k => (D k).outSeed)
  offset : HasWidth (fun k => (F k).offsetCode)
  rowCt : HasWidth (fun k => (F k).rowCtCode)
  key : HasWidth (fun k => (F k).keyCode)
  pad : HasWidth (fun k => (F k).padCode)
  seed : HasWidth (fun k => (F k).seedCode)
  message : HasWidth (fun k => (D k).message)

theorem sendTape_width (h : FieldWidths F D T) : HasWidth (fun k => sendCoins (F k) (T k)) := by
  unfold HasWidth
  simp only [sendCoins_width]
  exact unary_add' (unary_mul' h.rows h.label) (unary_add' h.odd
    (unary_add' h.salt (unary_add' h.offset (unary_add' h.offset
      (unary_add' (unary_mul' h.rows h.encryption) h.outSalt)))))

theorem recvTape_width (h : FieldWidths F D T) : HasWidth (fun k => recvCoins (F k) (T k) (D k)) := by
  unfold HasWidth
  simp only [recvCoins_width]
  exact unary_add' (unary_mul' h.rows (ComputableInPolyTime.const 1))
    (unary_add' (unary_mul' h.rows h.keygen) (unary_add' (unary_mul' h.rows h.pad)
      (unary_add' (unary_mul' h.rows h.pad) (unary_add' h.seed h.outSeed))))

theorem flight1_width (h : FieldWidths F D T) : HasWidth (fun k => flight1Code (F k)) :=
  width_pi (width_prod h.key (width_pi h.pad (ComputableInPolyTime.const 2))) h.rows

theorem packet_width (h : FieldWidths F D T) : HasWidth (fun k => packetCode (F k)) :=
  width_prod h.salt (width_prod h.offset (width_prod h.offset (width_pi h.rowCt h.rows)))

theorem choices_width (h : FieldWidths F D T) : HasWidth (fun k => choice (F k)) :=
  width_pi (ComputableInPolyTime.const 1) h.n

theorem flight4_width (h : FieldWidths F D T) : HasWidth (fun k => flight4 (F k) (D k)) :=
  width_prod (packet_width h) (width_pi (width_pi (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 2)) h.checks)

theorem pairs_width (h : FieldWidths F D T) : HasWidth (fun k => pairs (F k) (D k)) :=
  width_pi (width_pi h.message (ComputableInPolyTime.const 2)) h.n

theorem message_width (h : FieldWidths F D T) : HasWidth (fun k => message (F k) (D k)) := by
  unfold message
  apply width_tagged
  intro i
  fin_cases i
  · exact flight1_width h
  · exact flight4_width h
  · exact width_prod h.outSeed (choices_width h)
  · exact width_prod h.outSalt (pairs_width h)

theorem realReply_width (h : FieldWidths F D T) : HasWidth (fun k => realReply (F k) (D k)) :=
  CertifiedPartyUniform.width_option (message_width h)

theorem replyState_width (h : FieldWidths F D T) : HasWidth (fun k => replyStateCode (D k)) :=
  CertifiedPartyUniform.width_option (width_prod (flight4_width h) h.label)

theorem sender_width (h : FieldWidths F D T) : HasWidth (fun k => sender (F k) (T k) (D k)) :=
  width_prod (sendTape_width h) (width_prod (CertifiedPartyUniform.width_option (pairs_width h))
    (width_prod (replyState_width h) (width_prod (ComputableInPolyTime.const 1)
      (width_prod (realReply_width h) (realReply_width h)))))

theorem phase_width (h : FieldWidths F D T) : HasWidth (fun k => receiverPhase (F k) (D k)) := by
  unfold receiverPhase
  apply width_tagged
  intro i
  fin_cases i
  · exact ComputableInPolyTime.const 0
  · exact h.digest
  · exact width_pi h.label h.rows
  · exact CertifiedPartyUniform.width_option (width_pi h.message h.n)

theorem local_width (h : FieldWidths F D T) : HasWidth (fun k => localState (F k) (T k) (D k)) :=
  width_prod (sender_width h) (width_prod (recvTape_width h)
    (width_prod (CertifiedPartyUniform.width_option (choices_width h)) (phase_width h)))

end QromOT.BatchOT.Global.HonestQPTFrame
