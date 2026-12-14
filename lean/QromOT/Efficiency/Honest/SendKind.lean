import QromOT.Efficiency.Honest.FrameTags

/-! Sender flight selection on the packed state fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTDispatch

variable {P : Params}

def messageTag : FS.Message P → Word
  | .keys _ => [false,false]
  | .response _ => [true,false]
  | .correction _ => [false,true]
  | .payload _ => [true,true]

theorem messageTag_exact (D : Fields P) (m : FS.Message P) :
    (word (message P D) m).take 2 = messageTag m := by
  change (List.ofFn ((message P D).enc m)).take 2 = _
  unfold message
  rw [BitCode.transfer_enc,BitCode.taggedBy_enc,List.ofFn_fin_append]
  have take (a b : Word) (h : a.length = 2) : (a ++ b).take 2 = a := by
    rw [← h, List.take_left]
  rw [take _ _ List.length_ofFn]
  cases m with
  | keys _ => change List.ofFn (BitCode.natBits 2 0) = [false,false]; decide
  | response _ => change List.ofFn (BitCode.natBits 2 1) = [true,false]; decide
  | correction _ => change List.ofFn (BitCode.natBits 2 2) = [false,true]; decide
  | payload _ => change List.ofFn (BitCode.natBits 2 3) = [true,true]; decide

def inboxHas (w t : Word) : Bool :=
  w.headD false && decide ((w.drop 1).take 2 = t)

theorem inboxHas_exact (D : Fields P) (m : Option (FS.Message P)) (t : Word) :
    inboxHas (word (realReply P D) m) t = (m.any fun v => decide (messageTag v = t)) := by
  cases m with
  | none =>
    simp only [inboxHas,realReply,isSomeWord,Option.isSome_none,Bool.false_and,Option.any_none]
  | some v =>
    simp only [inboxHas,realReply,isSomeWord,Option.isSome_some,Bool.true_and,Option.any_some,
      somePayload,messageTag_exact]

theorem inboxHas_lift {α : Type} {input : α ↪ Word} {w : α → Word}
    (hw : ComputableInPolyTime w input encBits) (tagValue : Word) :
    ComputableInPolyTime (fun x => inboxHas (w x) tagValue) input encBool :=
  ((headD false).comp hw).bool_and' (decide_eq'
    (slice_lift hw (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const tagValue))

def sendTag (s : SendFlight P) : Word :=
  match s with
  | .idle => [false,false]
  | .response _ => [true,false]
  | .payload _ _ _ => [false,true]

/-- Packed tests inspect just the option flags, inbox tag, and sent flag. -/
def sendKind (inbox reply : Word) (sent : Bool) (pairs : Word) : Word :=
  if sent then [false,false]
  else if reply.headD false then
    if pairs.headD false && inboxHas inbox [false,true] then [false,true] else [false,false]
  else if inboxHas inbox [false,false] then [true,false] else [false,false]

theorem sendKind_exact (D : Fields P) (s : ReceiverRealReads.Memory P) :
    sendKind (word (realReply P D) s.fromReceiver) (word (replyStateCode D) s.sender)
      s.sentPayload (word (option (pairs P D)) s.pairs) = sendTag (sendFlight s) := by
  rcases s with ⟨c,p,r,b,out,inbox⟩
  simp only [sendKind,replyStateCode,isSomeWord,inboxHas_exact]
  cases inbox <;> (try cases ‹FS.Message P›) <;> cases r <;> cases b <;> cases p <;> rfl

theorem sendKind_lift {α : Type} {input : α ↪ Word} {inbox reply pairs : α → Word}
    {sent : α → Bool} (hi : ComputableInPolyTime inbox input encBits)
    (hr : ComputableInPolyTime reply input encBits) (hp : ComputableInPolyTime pairs input encBits)
    (hs : ComputableInPolyTime sent input encBool) :
    ComputableInPolyTime (fun x => sendKind (inbox x) (reply x) (sent x) (pairs x)) input encBits := by
  let idle := ComputableInPolyTime.const (encIn := input) (encOut := encBits) [false,false]
  have hr' : ComputableInPolyTime (fun x => (reply x).headD false) input encBool := (headD false).comp hr
  have hp' : ComputableInPolyTime (fun x => (pairs x).headD false) input encBool := (headD false).comp hp
  exact hs.ite idle (hr'.ite
    ((hp'.bool_and' (inboxHas_lift hi [false,true])).ite
      (ComputableInPolyTime.const [false,true]) idle)
    ((inboxHas_lift hi [false,false]).ite (ComputableInPolyTime.const [true,false]) idle))

end QromOT.BatchOT.Global.HonestQPTFrame
