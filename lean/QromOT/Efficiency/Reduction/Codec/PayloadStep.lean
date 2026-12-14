import QromOT.Efficiency.Reduction.Codec.StateSlots
import QromOT.Efficiency.Reduction.Codec.PayloadResult

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase rows)
open HonestQPTFrame
open HonestQPTField (Algebra Crypto)

variable {P : Params}

def senderOutSeed (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  (senderTapeAt T D st).drop ((recvCoins P T D).width - D.outSeed.width)

theorem senderOutSeed_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    senderOutSeed T D (word (senderPrefix P T D) (d,m)) = word D.outSeed m.coins.ab := by
  let r := m.coins
  let pre := word (rows P zmod2Code) r.b ++ word (rows P T.keygen) r.key ++
    word (rows P P.padCode) r.z ++ word (rows P P.padCode) r.d ++ word P.seedCode r.ρ
  have e : word (recvCoins P T D) r = pre ++ word D.outSeed r.ab := recvTapeWord_exact T D r
  have h := congrArg List.length e
  simp only [word_length,List.length_append] at h
  have hp : (recvCoins P T D).width - D.outSeed.width = pre.length := by omega
  rw [senderOutSeed,senderTapeAt_exact,hp]
  change (word (recvCoins P T D) r).drop pre.length = _
  rw [e,List.drop_left]

def senderWaitingLabels (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderPhaseAt T D st) 2 (rows P P.labCode).width

theorem senderWaitingLabels_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (lab : P.Row → P.L)
    (hp : m.phase = .waiting lab) :
    senderWaitingLabels T D (word (senderPrefix P T D) (d,m)) = word (rows P P.labCode) lab := by
  rw [senderWaitingLabels,senderPhaseAt_exact,hp,← waiting_word]
  unfold HonestQPTFrame.tag
  simpa only [word_length,show ([false,true] : Word).length = 2 from rfl] using
    slice_append [false,true] (word (rows P P.labCode) lab)
    (List.replicate ((receiverPhase P D).width - 2 - (word (rows P P.labCode) lab).length) false)

theorem payloadSlot_words (D : Fields P) (Y : P.Flight6) :
    ∃ rest : Word, word (realReply P D) (some (.payload Y)) =
      [true,true,true] ++ word P.outSaltCode Y.1 ++ word (pairs P D) Y.2 ++ rest := by
  rw [← encodeMessage_payload,encodeMessage,word_prod]
  let body := word P.outSaltCode Y.1 ++ word (pairs P D) Y.2
  refine ⟨List.replicate ((message P D).width - 2 - body.length) false ++
    List.replicate ((realReply P D).width - 1 - (HonestQPTFrame.tag [true,true] body (message P D).width).length) false,?_⟩
  simp only [HonestQPTFrame.tag,body,List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add]
  rfl

def senderPayloadSalt (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderInboxAt T D st) 3 P.outSaltCode.width

def senderPayloadCipher (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderInboxAt T D st) (3 + P.outSaltCode.width) (pairs P D).width

theorem senderPayloadSalt_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (Y : P.Flight6)
    (hy : m.fromSender = some (.payload Y)) :
    senderPayloadSalt T D (word (senderPrefix P T D) (d,m)) = word P.outSaltCode Y.1 := by
  obtain ⟨rest,h⟩ := payloadSlot_words D Y
  rw [senderPayloadSalt,senderInboxAt_exact,hy,h]
  simpa only [word_length,List.append_assoc,show ([true,true,true] : Word).length = 3 from rfl] using
    slice_append [true,true,true] (word P.outSaltCode Y.1) (word (pairs P D) Y.2 ++ rest)

theorem senderPayloadCipher_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (Y : P.Flight6)
    (hy : m.fromSender = some (.payload Y)) :
    senderPayloadCipher T D (word (senderPrefix P T D) (d,m)) = word (pairs P D) Y.2 := by
  obtain ⟨rest,h⟩ := payloadSlot_words D Y
  rw [senderPayloadCipher,senderInboxAt_exact,hy,h]
  have hs : ([true,true,true] ++ word P.outSaltCode Y.1).length = 3 + P.outSaltCode.width := by
    simp only [List.length_append,word_length]; rfl
  rw [← hs]
  simpa only [word_length] using
    slice_append ([true,true,true] ++ word P.outSaltCode Y.1) (word (pairs P D) Y.2) rest

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def senderPayloadStep {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (st : Word) : Word × Word :=
  senderPayloadResult (T k) (D k) st (fixedPayload sid eval x A B k
    (senderOutSeed (T k) (D k) st) ((senderChoiceAt (T k) (D k) st).drop 1)
    (senderWaitingLabels (T k) (D k) st) (senderPayloadSalt (T k) (D k) st)
    (senderPayloadCipher (T k) (D k) st))

theorem senderPayloadStep_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (x : X) (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (d : FS.KeyMemory.Coins (F k)) (m : FS.KeyMemory.Memory (F k))
    (lab : (F k).Row → (F k).L) (Y : (F k).Flight6) (σ : (F k).Choice)
    (hp : m.phase = .waiting lab) (hy : m.fromSender = some (.payload Y)) (hc : m.choice = some σ) :
    senderPayloadStep sid eval x A B k (word (senderPrefix (F k) (T k) (D k)) (d,m)) =
      let r := FS.KeyMemory.decoded m (receiverOn (tab sid).main (tab sid).bind
        (FS.KeyMemory.atPayload m lab) (.f6 Y))
      (word (realReply (F k) (D k)) r.1,word (senderPrefix (F k) (T k) (D k)) (d,r.2)) := by
  simp only [senderPayloadStep,senderOutSeed_exact,senderChoiceAt_exact,hc,senderOptionSome,
    List.drop_succ_cons,List.drop_zero,senderWaitingLabels_exact _ _ _ _ _ hp,
    senderPayloadSalt_exact _ _ _ _ _ hy,senderPayloadCipher_exact _ _ _ _ _ hy]
  rw [fixedPayload_exact sid eval A B k x tab exactEval,
    senderPayloadResult_exact]
  simp [receiverOn,FS.KeyMemory.atPayload,hc,Receiver.output,FS.KeyMemory.decoded]

end QromOT.BatchOT.Global.CertifiedFixedCodec
