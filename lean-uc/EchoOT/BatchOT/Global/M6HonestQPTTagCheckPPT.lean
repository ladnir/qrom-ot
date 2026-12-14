import EchoOT.BatchOT.Global.M6HonestQPTTagCheckRowsPPT

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTAddrWord
open M6HonestQPTFirst (LocalWidths readLocal readLocal_lift)
open M6HonestQPTFrame (FieldWidths FieldValidity)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k : α → ℕ}
  {tape seed packet tags digest : α → Word} {hist : α → List Word}

theorem initialCheck_lift (sid : Sid) (R : ReadFields F sid) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => initialCheck (F := F) sid (k a) (seed a)) input (encList encBits) := by
  let c := cons encBits
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    (c.comp ((addr_lift .setupShared wa hk (ComputableInPolyTime.const [])).prod
      (c.comp ((addr_lift .tweakExp wa hk hs).prod
        (c.comp ((addr_lift .checkExp wa hk hs).prod (ComputableInPolyTime.const [])))))))

theorem nextCheck_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) (hp : ComputableInPolyTime packet input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => nextCheck sid R A B I (k a) (tape a) (seed a) (packet a) (hist a))
      input (encList encBits) := by
  let hl := labelsPacked_lift sid R A B w wa hk ht hs hp hh
  let he := readLocal_lift sid R hk hh (addr_lift .checkExp wa hk hs)
  let ho := packetSalt_lift w hk hp
  let p := ComputableInPolyTime.fst input encUnary
  exact physicalBatch_lift sid (R.addressWidth.comp hk) (mapWithInput
    (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => receiverTagAddr A B I (k a) j (packetSalt (F (k a)) (packet a)) (seed a)
      (readLocal sid R (k a) (hist a) (expansion (F (k a)) (seed a)))
      (labelsPacked sid R A B (k a) (tape a) (seed a) (packet a) (hist a)))
    (receiverTagAddr_lift A B I w wa (hk.comp p) (ComputableInPolyTime.snd _ _) (ho.comp p) (hs.comp p)
      (he.comp p) (hl.comp p)))

theorem checkedFinish_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hs : ComputableInPolyTime seed input encBits) (hp : ComputableInPolyTime packet input encBits)
    (hg : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => checkedFinish sid R A B I (k a) (tape a) (seed a) (packet a) (tags a) (hist a))
      input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  have hformat : ComputableInPolyTime (fun a => formatOK B (k a) (packet a)) input encBool :=
    allWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
      (B.format.ppt.comp ((hk.comp p).prod (packetCt_lift w (hk.comp p) j (hp.comp p))))
  let hl := labelsPacked_lift sid R A B w wa hk ht hs hp hh
  let he := readLocal_lift sid R hk hh (addr_lift .checkExp wa hk hs)
  let ho := packetSalt_lift w hk hp
  have htags := allWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (test := fun a j => checkItem sid R A B I (k a) j (packetSalt (F (k a)) (packet a)) (seed a)
      (readLocal sid R (k a) (hist a) (expansion (F (k a)) (seed a)))
      (labelsPacked sid R A B (k a) (tape a) (seed a) (packet a) (hist a)) (tags a) (hist a))
    (checkItem_lift sid R A B I w wa (hk.comp p) j (ho.comp p) (hs.comp p)
      (he.comp p) (hl.comp p) (hg.comp p) (hh.comp p))
  exact (hformat.bool_and' htags).ite
    (bitsCons (ComputableInPolyTime.const true) hl) (ComputableInPolyTime.const [false])

theorem checkFlight_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hd : ComputableInPolyTime digest input encBits) (hp : ComputableInPolyTime packet input encBits)
    (hg : ComputableInPolyTime tags input encBits) :
    IsOraclePPTOn input encBits (fun a => checkFlight sid R A B I sf (k a) (tape a) (digest a) (packet a) (tags a)) := by
  let p := ComputableInPolyTime.fst input encBits
  let h := ComputableInPolyTime.snd input encBits
  let hbind := bindingWord_lift sid 1 R w hk hp
  let hchallenge := challengeWord_lift sid 1 R w v sf hf (hk.comp p) (hd.comp p) h
  let q := p.comp (ComputableInPolyTime.fst (encProd input encBits) encBits)
  let rho := ComputableInPolyTime.snd (encProd input encBits) encBits
  let ep := encProd (encProd input encBits) encBits
  let u := ComputableInPolyTime.fst ep (encList encBits)
  let th := ComputableInPolyTime.snd ep (encList encBits)
  have hstage := staged_ppt sid 1 R
    (next := fun a => nextCheck sid R A B I (k a.1.1) (tape a.1.1) a.2 (packet a.1.1))
    (finish := fun a => checkedFinish sid R A B I (k a.1.1) (tape a.1.1) a.2 (packet a.1.1) (tags a.1.1))
    (hk.comp q) (initialCheck_lift sid R wa (hk.comp q) rho)
    (by simpa only [Function.comp_def] using (nextCheck_lift sid R A B I w wa
      (hk.comp (q.comp u)) (ht.comp (q.comp u)) (rho.comp u) (hp.comp (q.comp u)) th))
    (by simpa only [Function.comp_def] using (checkedFinish_lift sid R A B I w wa
      (hk.comp (q.comp u)) (ht.comp (q.comp u)) (rho.comp u) (hp.comp (q.comp u)) (hg.comp (q.comp u)) th))
  exact hbind.bind_with (hchallenge.bind_with hstage)

end EchoOT.BatchOT.Global.M6HonestQPTTags
