import QromOT.Efficiency.Reduction.Codec.ScheduleResult
import QromOT.Security.FiatShamir.Key.Inline

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderKeysOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  (senderCoins P T D).width + (recvCoins P T D).width

def senderTickWord (T : TapeFields P) (D : Fields P) (st : Word) (start : Bool)
    (first : Word → Word) (onResponse onPayload : Word → Word × Word) : Word × Word :=
  let phase := slice st (senderPhaseOffset T D) 2
  let inbox := slice st (senderInOffset T D) 3
  let choiceSet := slice st (senderChoiceOffset T D) 1
  if start = true ∧ phase = [false,false] then
    let keys := slice st (senderKeysOffset T D) (flight1Code P).width
    senderFirstResult T D st keys (first keys)
  else if phase = [true,false] ∧ inbox = [true,true,false] ∧ choiceSet = [true] then
    onResponse st
  else if phase = [false,true] ∧ inbox = [true,true,true] ∧ choiceSet = [true] then
    onPayload st
  else (List.replicate (realReply P D).width false,st)

theorem senderKeysSlot (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    slice (word (senderPrefix P T D) (d,m)) (senderKeysOffset T D) (flight1Code P).width =
      word (flight1Code P) m.keys := by
  let pre := word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins
  let endWord := word (option (choice P)) m.choice ++ word (receiverPhase P D) m.phase ++
    word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender
  have hp : pre.length = senderKeysOffset T D := by
    simp only [pre,senderKeysOffset,List.length_append,word_length]
  rw [word_senderPrefix,← hp]
  simpa only [pre,endWord,word_length,List.append_assoc] using
    slice_append pre (word (flight1Code P) m.keys) endWord

theorem senderFirstResult_lift {F : ℕ → Params} {D : ∀ k, Fields (F k)}
    {T : ∀ k, TapeFields (F k)} {X : Type} {i : X ↪ Word} {k : X → ℕ}
    {st keys dg : X → Word} (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hkeys : ComputableInPolyTime keys i encBits) (hd : ComputableInPolyTime dg i encBits) :
    ComputableInPolyTime (fun x => senderFirstResult (T (k x)) (D (k x)) (st x) (keys x) (dg x))
      i (encProd encBits encBits) := by
  have hm := encodeMessage_ppt w hk (const [false,false]) hkeys
  let r := ((width_option (message_width w)).comp hk)
  let p := ((phase_width w).comp hk)
  let s' := put_lift hs hm ((senderOutOffset_ppt w wc).comp hk) r
  exact hm.prod (put_lift s' (tag_ppt (const [true,false]) hd p)
    ((senderPhaseOffset_ppt w wc).comp hk) p)

end QromOT.BatchOT.Global.CertifiedFixedCodec
