import EchoOT.BatchOT.Global.M6HonestQPTPayloadSend

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField ReceiverHonestProgram
open M6HonestQPTFirst (LocalWidths readLocal_lift)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ}
  {seed correction labels delta salt pairs bit : α → Word} {hist : α → List Word}

theorem sendAddr_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime correction input encBits)
    (hl : ComputableInPolyTime labels input encBits) (hd : ComputableInPolyTime delta input encBits)
    (ho : ComputableInPolyTime salt input encBits) (hb : ComputableInPolyTime bit input encBits) :
    ComputableInPolyTime (fun a => sendAddr A B (k a) (j a)
      (seed a) (correction a) (labels a) (delta a) (salt a) (bit a)) input encBits := by
  let a := xor_lift hb (choiceBit_lift hc hj)
  exact addr_lift .out wa hk (bitsAppend (bitsAppend (bitsAppend ho (index_lift' w hk hj)) a)
    (lamWord_lift A hk hd a (outAgg_lift A B w hk hj hs hl)))

theorem sendEntry_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime correction input encBits)
    (hl : ComputableInPolyTime labels input encBits) (hd : ComputableInPolyTime delta input encBits)
    (ho : ComputableInPolyTime salt input encBits) (hm : ComputableInPolyTime pairs input encBits)
    (hb : ComputableInPolyTime bit input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => sendEntry sid R A B (k a) (j a)
      (seed a) (correction a) (labels a) (delta a) (salt a) (pairs a) (bit a) (hist a)) input encBits :=
  payloadEntry_lift A B hk (chosenCipher_lift w hk hj hm hb)
    (readLocal_lift sid R hk hh (sendAddr_lift A B w wa hk hj hs hc hl hd ho hb))

def sendFlight (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed correction labels delta salt pairs : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  staged sid 0 R k (sendAddrs sid A B k seed correction labels delta salt) (fun _ => [])
    (sendPacked sid R A B k seed correction labels delta salt pairs)

theorem sendFlight_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (c : SendCoins (F k)) (m : (F k).Pairs) (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5) :
    sendFlight sid R A B k (word (D k).outSeed f5.1) (word (choice (F k)) f5.2)
      (word (rows (F k) (F k).labCode) c.r) (word (F k).labCode s.2) (word (F k).outSaltCode c.ζ)
      (word (M6NetworkCodecs.pairs (F k) (D k)) m) =
      (fun o => o.elim [] (word (flight6 (F k) (D k)))) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit) (ReceiverRealReads.payload (R.fallback k) c m s f5) := by
  rw [sendFlight,sendAddrs_exact,ReceiverRealReads.payload]
  apply staged_exact
  · intro t
    have he := readOrder_perm (∅ : Finset (F k).Addr)
    simp only [Finset.toList_empty] at he
    rw [he.eq_nil,List.map_nil]
  · intro t
    exact sendPacked_exact sid R A B k c m s f5 t

theorem sendFlight_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime correction input encBits)
    (hl : ComputableInPolyTime labels input encBits) (hd : ComputableInPolyTime delta input encBits)
    (ho : ComputableInPolyTime salt input encBits) (hm : ComputableInPolyTime pairs input encBits) :
    IsOraclePPTOn input encBits (fun a => sendFlight sid R A B (k a)
      (seed a) (correction a) (labels a) (delta a) (salt a) (pairs a)) := by
  let j := ComputableInPolyTime.snd input encUnary
  let p := ComputableInPolyTime.fst input encUnary
  have haddr (b : Bool) := mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun a j => sendAddr A B (k a) j (seed a) (correction a) (labels a) (delta a) (salt a) [b])
    (sendAddr_lift A B w wa (hk.comp p) j (hs.comp p) (hc.comp p) (hl.comp p) (hd.comp p) (ho.comp p)
      (ComputableInPolyTime.const [b]))
  have hi := physicalBatch_lift sid (R.addressWidth.comp hk) ((listAppend encBits).comp
    ((haddr false).prod (haddr true)))
  let ep := encProd input (encList encBits)
  let p' := ComputableInPolyTime.fst input (encList encBits)
  let pp := p'.comp (ComputableInPolyTime.fst ep encUnary)
  let hh := (ComputableInPolyTime.snd input (encList encBits)).comp (ComputableInPolyTime.fst ep encUnary)
  have hcell (b : Bool) := sendEntry_lift sid R A B w wa (hk.comp pp) (ComputableInPolyTime.snd ep encUnary)
    (hs.comp pp) (hc.comp pp) (hl.comp pp) (hd.comp pp) (ho.comp pp) (hm.comp pp) (ComputableInPolyTime.const [b]) hh
  have hf := bitsAppend (ho.comp p') (bitsFlatten
    (mapWithInput (ComputableInPolyTime.range.comp ((w.n.comp hk).comp p'))
      (f := fun (a : α × List Word) j =>
        sendEntry sid R A B (k a.1) j (seed a.1) (correction a.1) (labels a.1) (delta a.1) (salt a.1) (pairs a.1) [false] a.2 ++
        sendEntry sid R A B (k a.1) j (seed a.1) (correction a.1) (labels a.1) (delta a.1) (salt a.1) (pairs a.1) [true] a.2)
      (bitsAppend (hcell false) (hcell true))))
  exact staged_ppt sid 0 R (next := fun _ _ => []) (initial := fun a =>
    sendAddrs sid A B (k a) (seed a) (correction a) (labels a) (delta a) (salt a))
    (finish := fun a => sendPacked sid R A B (k a) (seed a) (correction a) (labels a) (delta a) (salt a) (pairs a))
    hk hi (ComputableInPolyTime.const []) hf

end EchoOT.BatchOT.Global.M6HonestQPTPayload
