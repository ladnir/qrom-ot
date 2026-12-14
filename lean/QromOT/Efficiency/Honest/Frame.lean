import QromOT.Efficiency.Execution.PartyUniformTagged
import QromOT.Efficiency.Honest.Dispatch

/-! Fixed-offset access to the sender state and receiver state suffix. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState

abbrev Word := List Bool

def slice (w : Word) (offset size : ℕ) : Word := (w.drop offset).take size

theorem slice_lift {α : Type} {input : α ↪ Word}
    {w : α → Word} {off size : α → ℕ}
    (hw : ComputableInPolyTime w input encBits) (ho : ComputableInPolyTime off input encUnary)
    (hs : ComputableInPolyTime size input encUnary) :
    ComputableInPolyTime (fun x => slice (w x) (off x) (size x)) input encBits :=
  bitsTakeWithInput (bitsDropWithInput hw ho) hs

/-- Update one fixed-width slot, preserving its prefix and suffix. -/
def put (w : Word) (off size : ℕ) (value : Word) : Word :=
  w.take off ++ value ++ w.drop (off + size)

theorem put_exact (pre v v' rest : Word) :
    put (pre ++ v ++ rest) pre.length v.length v' = pre ++ v' ++ rest := by
  simp [put, List.append_assoc, ← List.drop_drop]

theorem put_length (w v : Word) (off size : ℕ)
    (h : off + size ≤ w.length) (hv : v.length = size) :
    (put w off size v).length = w.length := by
  simp only [put,List.length_append,List.length_take,List.length_drop,hv]
  rw [Nat.min_eq_left (by omega)]
  omega

theorem put_lift {α : Type} {input : α ↪ Word}
    {w v : α → Word} {off size : α → ℕ}
    (hw : ComputableInPolyTime w input encBits) (hv : ComputableInPolyTime v input encBits)
    (ho : ComputableInPolyTime off input encUnary) (hs : ComputableInPolyTime size input encUnary) :
    ComputableInPolyTime (fun x => put (w x) (off x) (size x) (v x)) input encBits :=
  bitsAppend (bitsAppend (bitsTakeWithInput hw ho) hv)
    (bitsDropWithInput hw (unary_add' ho hs))

variable {P : Params}

abbrev replyStateCode (D : Fields P) := option ((flight4 P D).prod P.labCode)

def sendWord (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) : Word :=
  word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    word (replyStateCode D) s.sender ++ [s.sentPayload] ++
    word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver

theorem sendWord_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    word (sender P T D) s = sendWord T D s := by
  change word ((sendCoins P T).prod ((option (pairs P D)).prod
    ((replyStateCode D).prod (BitCode.bool.prod ((realReply P D).prod (realReply P D))))))
      (s.coins,s.pairs,s.sender,s.sentPayload,s.fromSender,s.fromReceiver) = _
  simp only [sendWord,CertifiedPartyUniform.word_prod,List.append_assoc]
  have h (b : Bool) : word BitCode.bool b = [b] := by cases b <;> rfl
  rw [h]

/-- The local state extends the exact same sender frame by three slots. -/
def localWord (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) : Word :=
  sendWord T D s.sender ++ word (recvCoins P T D) s.r ++
    word (option (choice P)) s.choice ++ word (receiverPhase P D) s.receiver

set_option maxHeartbeats 1600000 in
theorem localWord_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    word (localState P T D) s = localWord T D s := by
  change word ((sender P T D).prod
    ((recvCoins P T D).prod ((option (choice P)).prod (receiverPhase P D))))
      (s.sender,s.r,s.choice,s.receiver) = _
  simp only [CertifiedPartyUniform.word_prod,sendWord_exact,localWord,List.append_assoc]

def pairsOff (T : TapeFields P) := (sendCoins P T).width
def replyOff (T : TapeFields P) (D : Fields P) := pairsOff T + (option (pairs P D)).width
def sentOff (T : TapeFields P) (D : Fields P) := replyOff T D + (replyStateCode D).width
def fromSenderOff (T : TapeFields P) (D : Fields P) := sentOff T D + 1
def fromReceiverOff (T : TapeFields P) (D : Fields P) := fromSenderOff T D + (realReply P D).width
def recvTapeOff (T : TapeFields P) (D : Fields P) := (sender P T D).width
def choiceOff (T : TapeFields P) (D : Fields P) := recvTapeOff T D + (recvCoins P T D).width
def phaseOff (T : TapeFields P) (D : Fields P) := choiceOff T D + (option (choice P)).width

theorem slice_append (pre x rest : Word) : slice (pre ++ x ++ rest) pre.length x.length = x := by
  simp [slice,List.append_assoc]

theorem fromReceiver_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    slice (sendWord T D s) (fromReceiverOff T D) (realReply P D).width =
      word (realReply P D) s.fromReceiver := by
  simp only [sendWord,fromReceiverOff,fromSenderOff,sentOff,replyOff,pairsOff]
  let pre := word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    word (replyStateCode D) s.sender ++ [s.sentPayload] ++ word (realReply P D) s.fromSender
  have hp : pre.length = (sendCoins P T).width + (option (pairs P D)).width +
      (replyStateCode D).width + 1 + (realReply P D).width := by
    simp [pre,CertifiedPartyUniform.length_word]
    omega
  rw [← hp, ← CertifiedPartyUniform.length_word (realReply P D) s.fromReceiver]
  simpa only [List.append_nil] using slice_append pre (word (realReply P D) s.fromReceiver) []

theorem fromReceiver_put (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P)
    (x : Option (FS.Message P)) :
    put (sendWord T D s) (fromReceiverOff T D) (realReply P D).width
      (word (realReply P D) x) = sendWord T D {s with fromReceiver := x} := by
  simp only [sendWord,fromReceiverOff,fromSenderOff,sentOff,replyOff,pairsOff]
  let pre := word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    word (replyStateCode D) s.sender ++ [s.sentPayload] ++ word (realReply P D) s.fromSender
  have hp : pre.length = (sendCoins P T).width + (option (pairs P D)).width +
      (replyStateCode D).width + 1 + (realReply P D).width := by
    simp [pre,CertifiedPartyUniform.length_word]
    omega
  rw [← hp, ← CertifiedPartyUniform.length_word (realReply P D) s.fromReceiver]
  simpa only [List.append_nil] using put_exact pre (word (realReply P D) s.fromReceiver)
    (word (realReply P D) x) []

end QromOT.BatchOT.Global.HonestQPTFrame
