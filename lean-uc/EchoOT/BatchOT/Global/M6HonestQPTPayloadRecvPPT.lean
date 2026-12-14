import EchoOT.BatchOT.Global.M6HonestQPTPayloadRecv

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTFirst (LocalWidths rowWord_lift readLocal_lift)
open M6HonestQPTFrame (FieldWidths slice_lift tapeRow_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ}
  {seed choice labels salt cipher : α → Word} {hist : α → List Word}

theorem index_lift' (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => outIndex (F (k a)) (j a)) input encBits :=
  index_lift (indexWidth (w.n.comp hk)) hj

theorem outAgg_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hl : ComputableInPolyTime labels input encBits) :
    ComputableInPolyTime (fun a => outAgg A B (k a) (j a) (seed a) (labels a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let i := ComputableInPolyTime.snd input encUnary
  refine mixRows_lift A w.label w.rows hk
    (term := fun a i => (B.outRow.run (k a,seed a,outIndex (F (k a)) (j a),M6HonestQPTFirst.rowWord (F (k a)) i),
      M6HonestQPTFrame.tapeRow (F (k a)).labCode (labels a) i)) ?_
  exact (B.outRow.ppt.comp ((hk.comp p).prod ((hs.comp p).prod
    (((index_lift' w hk hj).comp p).prod (rowWord_lift w (hk.comp p) i))))).prod
      (tapeRow_lift w.label (hk.comp p) i (hl.comp p))

theorem choiceBit_lift (hc : ComputableInPolyTime choice input encBits)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => choiceBit (choice a) (j a)) input encBits :=
  slice_lift hc hj (ComputableInPolyTime.const 1)

theorem recvAddr_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime choice input encBits)
    (hl : ComputableInPolyTime labels input encBits) (ho : ComputableInPolyTime salt input encBits) :
    ComputableInPolyTime (fun a => recvAddr A B (k a) (j a) (seed a) (choice a) (labels a) (salt a))
      input encBits := by
  let b := choiceBit_lift hc hj
  let y := outAgg_lift A B w hk hj hs hl
  exact addr_lift .out wa hk (bitsAppend (bitsAppend (bitsAppend ho (index_lift' w hk hj))
    (xor_lift b (correctionBit_lift A hk b y))) y)

theorem chosenCipher_lift (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime cipher input encBits)
    {b : α → Word} (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun a => chosenCipher (F (k a)) (D (k a)) (cipher a) (b a) (j a)) input encBits := by
  let hwidth := w.message.comp hk
  let hpair := unary_mul' (ComputableInPolyTime.const 2) hwidth
  let hp := slice_lift hy (unary_mul' hj hpair) hpair
  exact slice_lift hp ((branch_lift hb).ite hwidth (ComputableInPolyTime.const 0)) hwidth

theorem recvOutput_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime choice input encBits)
    (hl : ComputableInPolyTime labels input encBits) (ho : ComputableInPolyTime salt input encBits)
    (hy : ComputableInPolyTime cipher input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => recvOutput sid R A B (k a) (j a) (seed a) (choice a) (labels a)
      (salt a) (cipher a) (hist a)) input encBits :=
  payloadEntry_lift A B hk (chosenCipher_lift w hk hj hy (choiceBit_lift hc hj))
    (readLocal_lift sid R hk hh (recvAddr_lift A B w wa hk hj hs hc hl ho))

theorem receive_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hc : ComputableInPolyTime choice input encBits)
    (hl : ComputableInPolyTime labels input encBits) (ho : ComputableInPolyTime salt input encBits)
    (hy : ComputableInPolyTime cipher input encBits) :
    IsOraclePPTOn input encBits (fun a => receive sid R A B (k a) (seed a) (choice a) (labels a) (salt a) (cipher a)) := by
  let idx := ComputableInPolyTime.snd input encUnary
  let p := ComputableInPolyTime.fst input encUnary
  have hi := physicalBatch_lift sid (R.addressWidth.comp hk)
    (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
      (f := fun a j => recvAddr A B (k a) j (seed a) (choice a) (labels a) (salt a))
      (recvAddr_lift A B w wa (hk.comp p) idx (hs.comp p) (hc.comp p) (hl.comp p) (ho.comp p)))
  let ep := encProd input (encList encBits)
  let p' := ComputableInPolyTime.fst input (encList encBits)
  let pp := p'.comp (ComputableInPolyTime.fst ep encUnary)
  let hhist := (ComputableInPolyTime.snd input (encList encBits)).comp (ComputableInPolyTime.fst ep encUnary)
  have hf := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp ((w.n.comp hk).comp p'))
    (f := fun (a : α × List Word) j =>
      recvOutput sid R A B (k a.1) j (seed a.1) (choice a.1) (labels a.1) (salt a.1) (cipher a.1) a.2)
    (recvOutput_lift sid R A B w wa (hk.comp pp) (ComputableInPolyTime.snd ep encUnary)
      (hs.comp pp) (hc.comp pp) (hl.comp pp) (ho.comp pp) (hy.comp pp) hhist))
  exact staged_ppt sid 1 R
    (next := fun _ _ => []) (finish := fun a => recvPackedOutput sid R A B (k a)
      (seed a) (choice a) (labels a) (salt a) (cipher a)) hk hi (ComputableInPolyTime.const []) hf

end EchoOT.BatchOT.Global.M6HonestQPTPayload
