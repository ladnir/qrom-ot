import QromOT.Efficiency.Honest.Normalize

/-! Uniform normalization of the real schedule request before dispatch. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem schedule_width (w : FieldWidths F D T) : HasWidth (fun k => schedule (F k) (D k)) := by
  unfold schedule
  apply width_tagged
  intro i
  fin_cases i
  · exact ComputableInPolyTime.const 1
  · exact width_prod (ComputableInPolyTime.const 1) (message_width w)
  · exact ComputableInPolyTime.const 1

theorem valid_schedule (w : FieldWidths F D T) (v : FieldValidity F D T) :
    HasValidation (fun k => schedule (F k) (D k)) := by
  unfold schedule
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const partyIndex
  · exact valid_prod (valid_const partyIndex) (valid_message w v) (ComputableInPolyTime.const 1)
  · exact valid_const partyIndex
  · exact ComputableInPolyTime.const 1
  · exact width_prod (ComputableInPolyTime.const 1) (message_width w)
  · exact ComputableInPolyTime.const 1

private def ScheduleFields (P : Params) : Fin 3 → Type := ![Fin 2,Fin 2 × FS.Message P,Fin 2]

private def scheduleCodec (D : Fields P) : (i : Fin 3) → BitCode (ScheduleFields P i) :=
  Fin.cases partyIndex (Fin.cases (partyIndex.prod (message P D))
    (Fin.cases partyIndex (fun i => nomatch i)))

private theorem schedule_default_word (D : Fields P) :
    word (schedule P D) (.read 0) = tag [false,true] [false] (schedule P D).width := by
  change word (BitCode.tagged (scheduleCodec D)) ⟨(2 : Fin 3),(0 : Fin 2)⟩ = _
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => scheduleCodec D) 0 2 (0 : Fin 2)]
  have ht : CertifiedPartyUniform.tagWord (2 : Fin 3) = [false,true] := by decide
  rw [ht]
  have hzero : word (scheduleCodec D 2) (0 : Fin 2) = [false] := by
    change word partyIndex 0 = [false]
    decide
  have hwidth : (scheduleCodec D 2).width = 1 := rfl
  rw [hzero,hwidth]
  have hw : (schedule P D).width = 2 + BitCode.supWidth (Equiv.refl _) (scheduleCodec D) := rfl
  rw [hw]
  simp [tag]

theorem schedule_default_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => word (schedule (F k) (D k)) (.read 0)) encUnary encBits :=
  (tag_ppt (ComputableInPolyTime.const [false,true]) (ComputableInPolyTime.const [false])
    (schedule_width w)).of_enc_eq fun k => congrArg encBits (schedule_default_word (D k))

theorem schedule_normalize (w : FieldWidths F D T) (v : FieldValidity F D T) :
    ComputableInPolyTime (fun x : SizedWord =>
      word (schedule (F x.1) (D x.1)) (readWord (schedule (F x.1) (D x.1)) (.read 0) x.2))
      encSizedWord encBits :=
  normalize_ppt (fun k => schedule (F k) (D k)) (fun _ => .read 0) (valid_schedule w v)
    (schedule_default_ppt w)

end QromOT.BatchOT.Global.HonestQPTFrame
