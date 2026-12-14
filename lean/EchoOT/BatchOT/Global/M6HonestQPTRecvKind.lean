import EchoOT.BatchOT.Global.M6HonestQPTSendKind

/-! Receiver flight selection on the packed state fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTDispatch
open M6HonestQPTState (receiverPhase)

variable {P : Params}

def phaseTag : FS.ReceiverPhase P → Word
  | .start => [false,false]
  | .checking _ => [true,false]
  | .waiting _ => [false,true]
  | .done _ => [true,true]

theorem phaseTag_exact (D : Fields P) (s : FS.ReceiverPhase P) :
    (word (receiverPhase P D) s).take 2 = phaseTag s := by
  change (List.ofFn ((receiverPhase P D).enc s)).take 2 = _
  unfold receiverPhase
  rw [BitCode.transfer_enc,BitCode.taggedBy_enc,List.ofFn_fin_append]
  have take (a b : Word) (h : a.length = 2) : (a ++ b).take 2 = a := by
    rw [← h,List.take_left]
  rw [take _ _ List.length_ofFn]
  cases s with
  | start => change List.ofFn (BitCode.natBits 2 0) = [false,false]; decide
  | checking _ => change List.ofFn (BitCode.natBits 2 1) = [true,false]; decide
  | waiting _ => change List.ofFn (BitCode.natBits 2 2) = [false,true]; decide
  | done _ => change List.ofFn (BitCode.natBits 2 3) = [true,true]; decide

def recvTag : RecvFlight P → Word
  | .idle => [false,false]
  | .first => [true,false]
  | .check _ _ _ => [false,true]
  | .payload _ _ _ => [true,true]

/-- Starting on delivery is allowed once. A checking or waiting receiver also
requires the corresponding message and a present choice. -/
def recvKind (start : Bool) (phase inbox choice : Word) : Word :=
  let tag := phase.take 2
  if tag = [false,false] then
    if start then [true,false] else [false,false]
  else if choice.headD false then
    if (decide (tag = [true,false]) && inboxHas inbox [true,false]) then [false,true]
    else if (decide (tag = [false,true]) && inboxHas inbox [true,true]) then [true,true]
    else [false,false]
  else [false,false]

theorem recvKind_exact (D : Fields P) (start : Bool) (s : OTReal.Local P) :
    recvKind start (word (receiverPhase P D) s.receiver)
      (word (realReply P D) s.sender.fromSender) (word (option (choice P)) s.choice) =
      recvTag (recvFlight start s) := by
  rcases s with ⟨⟨c,p,r,b,out,inn⟩,t,choice,phase⟩
  simp only [recvKind,isSomeWord,phaseTag_exact,inboxHas_exact]
  cases phase <;> cases start <;> cases out <;> (try cases ‹FS.Message P›) <;> cases choice <;> rfl

theorem recvKind_lift {α : Type} {input : α ↪ Word} {phase inbox choice : α → Word}
    {start : α → Bool} (hp : ComputableInPolyTime phase input encBits)
    (hi : ComputableInPolyTime inbox input encBits) (hc : ComputableInPolyTime choice input encBits)
    (hs : ComputableInPolyTime start input encBool) :
    ComputableInPolyTime (fun x => recvKind (start x) (phase x) (inbox x) (choice x)) input encBits := by
  let idle := ComputableInPolyTime.const (encIn := input) (encOut := encBits) [false,false]
  have hc' : ComputableInPolyTime (fun x => (choice x).headD false) input encBool := (headD false).comp hc
  have ht (w : Word) : ComputableInPolyTime (fun x => decide ((phase x).take 2 = w)) input encBool :=
    decide_eq' (bitsTakeWithInput hp (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const w)
  simpa only [recvKind,decide_eq_true_eq] using (ht [false,false]).ite
    (hs.ite (ComputableInPolyTime.const [true,false]) idle)
    (hc'.ite (((ht [true,false]).bool_and' (inboxHas_lift hi [true,false])).ite
      (ComputableInPolyTime.const [false,true])
      (((ht [false,true]).bool_and' (inboxHas_lift hi [true,true])).ite
        (ComputableInPolyTime.const [true,true]) idle)) idle)

end EchoOT.BatchOT.Global.M6HonestQPTFrame
