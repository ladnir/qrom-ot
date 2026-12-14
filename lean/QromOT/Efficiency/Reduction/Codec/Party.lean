import QromOT.Efficiency.Reduction.Codec.PartyTags

/-! Word transition for the corrupt-sender party port. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderChoiceOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  (senderCoins P T D).width + (recvCoins P T D).width + (flight1Code P).width

def senderPartyWord (T : TapeFields P) (D : Fields P) (st req : Word) : Word × Word :=
  let off := senderChoiceOffset T D
  let n := (choice P).width
  let reply := (partyReply P D).width
  let reject := (List.replicate reply false,st)
  let tag := slice req 1 2
  if req.take 1 = [true] then
    if tag = tagWord (1 : Fin 3) ∧ slice st off 1 = [false] then
      (reject.1,put st off (1 + n) (true :: slice req 3 n))
    else if tag = tagWord (2 : Fin 3) ∧ slice st (off + (1 + n)) 2 = tagWord (3 : Fin 4) then
      (true :: slice st (off + (1 + n) + 2) (reply - 1),st)
    else reject
  else reject

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

theorem senderPartyWord_ppt (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k))) :
    ComputableInPolyTime
      (fun p : ℕ × Word × Word => senderPartyWord (T p.1) (D p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) := by
  let hk := fst encUnary (encProd encBits encBits)
  let pair := snd encUnary (encProd encBits encBits)
  let st := (fst encBits encBits).comp pair
  let req := (snd encBits encBits).comp pair
  let off := unary_add' (unary_add' (wc.comp hk) ((recvTape_width w).comp hk))
    ((flight1_width w).comp hk)
  let n := (choices_width w).comp hk
  let choiceSize := unary_add' (const 1) n
  let phaseOff := unary_add' off choiceSize
  have wr : HasWidth (fun k => partyReply (F k) (D k)) := by
      simpa only [HasWidth,partyReply_width] using
      unary_add' (const 2) (unary_mul' w.n w.message)
  let reply := wr.comp hk
  let reject := ((bitsReplicate false).comp reply).prod st
  let rightParty := decide_eq' (bitsTakeWithInput req (const 1)) (const [true])
  let tag := slice_lift req (const 1) (const 2)
  let choose := (decide_eq' tag (const (tagWord (1 : Fin 3)))).bool_and'
    (decide_eq' (slice_lift st off (const 1)) (const [false]))
  let selected := put_lift st (bitsCons (const true) (slice_lift req (const 3) n)) off choiceSize
  let poll := (decide_eq' tag (const (tagWord (2 : Fin 3)))).bool_and'
    (decide_eq' (slice_lift st phaseOff (const 2)) (const (tagWord (3 : Fin 4))))
  let out := bitsCons (const true) (slice_lift st (unary_add' phaseOff (const 2))
    (unary_sub' reply (const 1)))
  refine (rightParty.ite (choose.ite
    (((bitsReplicate false).comp reply).prod selected) (poll.ite (out.prod st) reject)) reject
      ).of_enc_eq fun p => ?_
  simp only [senderPartyWord, senderChoiceOffset, Function.comp_apply, decide_eq_true_eq,
    Bool.and_eq_true]
  congr 1
end QromOT.BatchOT.Global.CertifiedFixedCodec
