import EchoOT.BatchOT.Global.M6HonestQPTLocalSchedule

/-! Uniform scheduling, including authorization, injection, and passive polling. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSchedule

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTSender (OddWord fromSenderOff_width fromReceiverOff_width)
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame hiding Word
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k : α → ℕ} {q s : α → Word}

theorem header_lift (hq : ComputableInPolyTime q input encBits) :
    ComputableInPolyTime (fun a => header (q a)) input encBits :=
  bitsTakeWithInput hq (ComputableInPolyTime.const 2)

theorem party_lift (hq : ComputableInPolyTime q input encBits) :
    ComputableInPolyTime (fun a => party (q a)) input encBool :=
  branch_lift (bitsDropWithInput hq (ComputableInPolyTime.const 2))

theorem idle_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => idle (F (k a)) (D (k a)) (s a)) :=
  (((bitsReplicate false).comp ((realReply_width w).comp hk)).prod hs).isOraclePPTOn

theorem poll_lift (w : FieldWidths F D T) {i : α → Bool} (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime i input encBool) (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => poll (T (k a)) (D (k a)) (i a) (s a)) :=
  ((slice_lift hs (ComputableInPolyTime.ite hi ((fromReceiverOff_width w).comp hk)
    ((fromSenderOff_width w).comp hk)) ((realReply_width w).comp hk)).prod hs).isOraclePPTOn

theorem insertMessage_lift (w : FieldWidths F D T) {i : α → Bool}
    (hk : ComputableInPolyTime k input encUnary) (hi : ComputableInPolyTime i input encBool)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => insertMessage (T (k a)) (D (k a)) (i a) (q a) (s a)) input encBits :=
  let rep := (realReply_width w).comp hk
  put_lift hs (tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) ((message_width w).comp hk)) rep)
    (ComputableInPolyTime.ite hi ((fromReceiverOff_width w).comp hk) ((fromSenderOff_width w).comp hk)) rep

variable (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)

include w v wa hf in
theorem senderSchedule_lift (hk : ComputableInPolyTime k input encUnary)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun a => senderSchedule sid R A B O I sf (k a) (q a) (s a)) := by
  let htag := header_lift hq
  let hi := party_lift hq
  let htest (tag : Word) := decide_eq' htag (ComputableInPolyTime.const tag)
  let send {s : α → Word} (h : ComputableInPolyTime s input encBits) :=
    M6HonestQPTSender.activation_lift sid R A B O I sf w v wa hf hk h
  let hzero := idle_lift w hk hs
  exact IsOraclePPTOn.ite (htest [false,true]) (poll_lift w hk hi hs)
    (IsOraclePPTOn.ite (htest [false,false]) (IsOraclePPTOn.ite hi hzero (send hs))
      (IsOraclePPTOn.ite hi (send (insertMessage_lift w hk (ComputableInPolyTime.const true) hq hs)) hzero))

include w v wa hf in
theorem sendLocal_lift (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => sendLocal sid R A B O I sf (k a) (s a)) := by
  let hw := (sender_width w).comp hk
  have hsender := M6HonestQPTSender.activation_lift sid R A B O I sf w v wa hf hk (bitsTakeWithInput hs hw)
  let p := ComputableInPolyTime.fst input (encProd encBits encBits)
  let u := ComputableInPolyTime.snd input (encProd encBits encBits)
  let r := (ComputableInPolyTime.fst encBits encBits).comp u
  let out := (ComputableInPolyTime.snd encBits encBits).comp u
  exact hsender.map_with (r.prod (bitsAppend out (bitsDropWithInput (hs.comp p) (hw.comp p))))

include w v wa hf in
theorem localSchedule_lift (hk : ComputableInPolyTime k input encUnary)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits)
    {c₀ c₁ : α → Bool} (hc₀ : ComputableInPolyTime c₀ input encBool) (hc₁ : ComputableInPolyTime c₁ input encBool) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun a => localSchedule sid R A B O I sf (k a) (c₀ a) (c₁ a) (q a) (s a)) := by
  let htag := header_lift hq
  let hi := party_lift hq
  let htest (tag : Word) := decide_eq' htag (ComputableInPolyTime.const tag)
  let send {s : α → Word} (h : ComputableInPolyTime s input encBits) :=
    sendLocal_lift sid R A B O I sf w v wa hf hk h
  let recv {s : α → Word} (start : Bool) (h : ComputableInPolyTime s input encBits) :=
    M6HonestQPTReceiver.activation_lift sid R A B I sf w v wa hf hk (ComputableInPolyTime.const start) h
  let z {s : α → Word} (h : ComputableInPolyTime s input encBits) := idle_lift w hk h
  let inject (i : Bool) := insertMessage_lift w hk (ComputableInPolyTime.const i) hq hs
  exact IsOraclePPTOn.ite (htest [false,true]) (poll_lift w hk hi hs)
    (IsOraclePPTOn.ite (htest [false,false])
      (IsOraclePPTOn.ite hi (IsOraclePPTOn.ite hc₁ (z hs) (recv true hs))
        (IsOraclePPTOn.ite hc₀ (z hs) (send hs)))
      (IsOraclePPTOn.ite hi
        (IsOraclePPTOn.ite hc₁ (IsOraclePPTOn.ite hc₀ (z (inject true)) (send (inject true))) (z hs))
        (IsOraclePPTOn.ite hc₀ (IsOraclePPTOn.ite hc₁ (z (inject false)) (recv false (inject false))) (z hs))))

end EchoOT.BatchOT.Global.M6HonestQPTSchedule
