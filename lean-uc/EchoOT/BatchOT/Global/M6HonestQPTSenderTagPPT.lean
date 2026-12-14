import EchoOT.BatchOT.Global.M6HonestQPTSenderTag

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths readLocal readLocal_lift)
open M6HonestQPTTags (CheckIndex columnAgg_lift)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape seed bit : α → Word} {hist : α → List Word}

theorem tagFirst_lift (sid : Sid) (R : ReadFields F sid) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => tagFirst (F (k a)) sid (seed a)) input (encList encBits) :=
  physicalBatch_lift sid (R.addressWidth.comp hk)
    ((cons encBits).comp ((addr_lift .checkExp wa hk hs).prod
      ((cons encBits).comp ((addr_lift .tweakExp wa hk hs).prod (ComputableInPolyTime.const [])))))

theorem delta_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => M6HonestQPTTags.deltaOut A B (k a) (O.run (k a,tapeOdd (T (k a)) (tape a)))
      (readLocal sid R (k a) (hist a) (M6HonestQPTTags.tweak (F (k a)) (seed a)))) input encBits :=
  A.labAdd.lift hk (O.lift hk (tapeOdd_lift w hk ht))
    (B.tweak.ppt.comp (hk.prod (readLocal_lift sid R hk hh (addr_lift .tweakExp wa hk hs))))

theorem tagAddr_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hb : ComputableInPolyTime bit input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tagAddr sid R A B O I (k a) (j a) (tape a) (seed a) (bit a) (hist a))
      input encBits := by
  let he := readLocal_lift sid R hk hh (addr_lift .checkExp wa hk hs)
  let hl := tapeLabels_lift w hk ht
  let hd := delta_lift sid R A B O w wa hk ht hs hh
  exact addr_lift .bit wa hk (bitsAppend
    (bitsAppend (bitsAppend (bitsAppend (tapeSalt_lift w hk ht) hs) (I.ppt.comp (hk.prod hj))) hb)
    (lamWord_lift A hk hd hb (columnAgg_lift A B I w hk hj he hl)))

theorem tagNext_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tagNext sid R A B O I (k a) (tape a) (seed a) (hist a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  have h (b : Bool) := mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => tagAddr sid R A B O I (k a) j (tape a) (seed a) [b] (hist a))
    (tagAddr_lift sid R A B O I w wa (hk.comp p) j (ht.comp p) (hs.comp p) (ComputableInPolyTime.const [b]) (hh.comp p))
  exact physicalBatch_lift sid (R.addressWidth.comp hk) ((listAppend encBits).comp ((h false).prod (h true)))

theorem tagFinish_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tagFinish sid R A B O I (k a) (tape a) (seed a) (hist a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  have hf (b : Bool) := B.bitOut.ppt.comp ((hk.comp p).prod
    (readLocal_lift sid R (hk.comp p) (hh.comp p) (tagAddr_lift sid R A B O I w wa
      (hk.comp p) j (ht.comp p) (hs.comp p) (ComputableInPolyTime.const [b]) (hh.comp p))))
  exact bitsAppend (bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => tagItem sid R A B O I (k a) j (tape a) (seed a) [false] (hist a) ++
      tagItem sid R A B O I (k a) j (tape a) (seed a) [true] (hist a))
    (bitsAppend (hf false) (hf true)))) (delta_lift sid R A B O w wa hk ht hs hh)

theorem tagPhase_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) :
    IsOraclePPTOn input encBits (fun a => tagPhase sid R A B O I (k a) (tape a) (seed a)) := by
  let ep := encList encBits
  let p := ComputableInPolyTime.fst input ep
  let h := ComputableInPolyTime.snd input ep
  exact staged_ppt sid 0 R (next := fun a => tagNext sid R A B O I (k a) (tape a) (seed a))
    (finish := fun a => tagFinish sid R A B O I (k a) (tape a) (seed a)) hk
    (tagFirst_lift sid R wa hk hs)
    (by simpa only [Function.comp_def] using (tagNext_lift sid R A B O I w wa (hk.comp p) (ht.comp p) (hs.comp p) h))
    (by simpa only [Function.comp_def] using (tagFinish_lift sid R A B O I w wa (hk.comp p) (ht.comp p) (hs.comp p) h))

end EchoOT.BatchOT.Global.M6HonestQPTSender
