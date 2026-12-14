import EchoOT.BatchOT.Global.M6HonestQPTTagCheckFlight

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTAddrWord
open M6HonestQPTFirst (LocalWidths readLocal_lift)
open M6HonestQPTFrame (FieldWidths slice_lift tapeRow_lift recvBit_lift recvKey_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ}
  {tape seed packet tags salt exp labels : α → Word} {hist : α → List Word}

theorem packetSalt_lift (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime packet input encBits) :
    ComputableInPolyTime (fun a => packetSalt (F (k a)) (packet a)) input encBits :=
  bitsTakeWithInput hp (w.salt.comp hk)

theorem packetCt_lift (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hp : ComputableInPolyTime packet input encBits) :
    ComputableInPolyTime (fun a => packetCt (F (k a)) (packet a) (j a)) input encBits :=
  tapeRow_lift w.rowCt hk hj (bitsDropWithInput hp (unary_add' (w.salt.comp hk)
    (unary_mul' (ComputableInPolyTime.const 2) (w.offset.comp hk))))

theorem packetOffset_lift (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime packet input encBits)
    {bit : α → Word} (hb : ComputableInPolyTime bit input encBits) :
    ComputableInPolyTime (fun a => packetOffset (F (k a)) (packet a) (bit a)) input encBits :=
  slice_lift hp (unary_add' (w.salt.comp hk)
    ((branch_lift hb).ite (w.offset.comp hk) (ComputableInPolyTime.const 0))) (w.offset.comp hk)

theorem labelRow_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hp : ComputableInPolyTime packet input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => labelRow sid R A B (k a) (j a) (tape a) (seed a) (packet a) (hist a))
      input encBits := by
  let hb := recvBit_lift w hk hj ht
  exact receiverDecodedRow_lift A B hk (readLocal_lift sid R hk hh (addr_lift .setupShared wa hk (ComputableInPolyTime.const [])))
    (recvKey_lift w hk hj ht) (packetCt_lift w hk hj hp) hb (packetOffset_lift w hk hp hb)
    (readLocal_lift sid R hk hh (addr_lift .tweakExp wa hk hs))

theorem labelsPacked_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) (hp : ComputableInPolyTime packet input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => labelsPacked sid R A B (k a) (tape a) (seed a) (packet a) (hist a))
      input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a i => labelRow sid R A B (k a) i (tape a) (seed a) (packet a) (hist a))
    (labelRow_lift sid R A B w wa (hk.comp p) (ComputableInPolyTime.snd _ _) (ht.comp p) (hs.comp p)
      (hp.comp p) (hh.comp p)))

theorem receiverTagAddr_lift (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ho : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits)
    (he : ComputableInPolyTime exp input encBits) (hl : ComputableInPolyTime labels input encBits) :
    ComputableInPolyTime (fun a => receiverTagAddr A B I (k a) (j a)
      (salt a) (seed a) (exp a) (labels a)) input encBits := by
  let h := columnAgg_lift A B I w hk hj he hl
  exact addr_lift .bit wa hk (bitsAppend (bitsAppend (bitsAppend (bitsAppend ho hs
      ) (I.ppt.comp (hk.prod hj))) (A.parity.lift hk h)) h)

theorem tagAt_lift (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tags input encBits) {bit : α → Word}
    (hb : ComputableInPolyTime bit input encBits) :
    ComputableInPolyTime (fun a => tagAt (tags a) (bit a) (j a)) input encBits :=
  slice_lift (slice_lift ht (unary_mul' hj (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 2))
    ((branch_lift hb).ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 1)

theorem checkItem_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ho : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits)
    (he : ComputableInPolyTime exp input encBits) (hl : ComputableInPolyTime labels input encBits)
    (ht : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => checkItem sid R A B I (k a) (j a) (salt a) (seed a)
      (exp a) (labels a) (tags a) (hist a)) input encBool :=
  checkBit_lift B hk (tagAt_lift hj ht (A.parity.lift hk (columnAgg_lift A B I w hk hj he hl)))
    (readLocal_lift sid R hk hh (receiverTagAddr_lift A B I w wa hk hj ho hs he hl))

end EchoOT.BatchOT.Global.M6HonestQPTTags
