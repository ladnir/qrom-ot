import QromOT.Efficiency.Honest.FramePPT

/-! Pack state outputs at their native fixed widths. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState

variable {P : Params}

def encodeMessage (P : Params) (D : Fields P) (header payload : Word) : Word :=
  tag [true] (tag header payload (message P D).width) (realReply P D).width

private def MsgField (P : Params) : Fin 4 → Type := ![P.Flight1,P.Flight4,P.Flight5,P.Flight6]

private def msgCodec (D : Fields P) : (i : Fin 4) → BitCode (MsgField P i) :=
  Fin.cases (flight1Code P) (Fin.cases (flight4 P D)
    (Fin.cases (flight5 P D) (Fin.cases (flight6 P D) (fun i => nomatch i))))

private theorem encodeMessage_tagged (D : Fields P) (i : Fin 4) (x : MsgField P i)
    (m : FS.Message P)
    (hm : word (message P D) m = word (BitCode.tagged (msgCodec D)) ⟨i,x⟩) :
    encodeMessage P D (CertifiedPartyUniform.tagWord i) (word (msgCodec D i) x) =
      word (realReply P D) (some m) := by
  rw [encodeMessage,realReply,word_some,hm]
  apply congrArg (fun w => tag [true] w (option (message P D)).width)
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => msgCodec D) 0 i x]
  simp only [tag,List.length_ofFn,CertifiedPartyUniform.length_word]
  have h : (message P D).width = BitCode.tagWidth 4 + BitCode.supWidth (Equiv.refl _) (msgCodec D) := rfl
  rw [h,Nat.add_sub_cancel_left]

theorem encodeMessage_keys (D : Fields P) (K : P.Flight1) :
    encodeMessage P D [false,false] (word (flight1Code P) K) =
      word (realReply P D) (some (.keys K)) :=
  encodeMessage_tagged D 0 K (.keys K) rfl

theorem encodeMessage_response (D : Fields P) (L : P.Flight4) :
    encodeMessage P D [true,false] (word (flight4 P D) L) =
      word (realReply P D) (some (.response L)) :=
  encodeMessage_tagged D 1 L (.response L) rfl

theorem encodeMessage_correction (D : Fields P) (u : P.Flight5) :
    encodeMessage P D [false,true] (word (flight5 P D) u) =
      word (realReply P D) (some (.correction u)) :=
  encodeMessage_tagged D 2 u (.correction u) rfl

theorem encodeMessage_payload (D : Fields P) (Y : P.Flight6) :
    encodeMessage P D [true,true] (word (flight6 P D) Y) =
      word (realReply P D) (some (.payload Y)) :=
  encodeMessage_tagged D 3 Y (.payload Y) rfl


theorem encodeMessage_width (D : Fields P) (header payload : Word)
    (h : header.length + payload.length ≤ (message P D).width) :
    (encodeMessage P D header payload).length = (realReply P D).width := by
  unfold encodeMessage
  apply tag_length
  rw [tag_length _ _ _ h]
  simp [realReply,option_width]

theorem encodeMessage_ppt {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
    (w : FieldWidths F D T) {α : Type} {input : α ↪ Word}
    {k : α → ℕ} {header payload : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hh : ComputableInPolyTime header input encBits)
    (hp : ComputableInPolyTime payload input encBits) :
    ComputableInPolyTime (fun x => encodeMessage (F (k x)) (D (k x)) (header x) (payload x)) input encBits :=
  tag_ppt (ComputableInPolyTime.const [true]) (tag_ppt hh hp ((message_width w).comp hk))
    ((realReply_width w).comp hk)

end QromOT.BatchOT.Global.HonestQPTFrame
