import EchoOT.BatchOT.Global.M6PassiveQPTNativeView
/-! # Strict running time for the passive view -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EchoOT.BatchOT.Global.M6PassiveQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact SessionRouting ReceiverPhysicalTrigger
open M6PassiveQPTAdvance M6SimQPTExplicit M6SimQPT M6NetworkPorts M6NetworkCodecs
open M6SimLower BasisGates ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTFrame

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open M6HonestQPTState M6HonestQPTField M6HonestQPTSender M6PartyUniform M6HonestQPTSparse
open M6HonestQPTTags (CheckIndex)
open EchoOT.BatchOTq.Passive Receiver.Rows

variable {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
  (M : MaskTails H tl) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))

open M6HonestQPTAddrWord
open M6HonestQPTFirst (LocalWidths)

theorem nativeView_lift (w : FieldWidths F D T) (wa : LocalWidths F) (htl : HasWidth tl)
    (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    {X : Type} {input : X ↪ List Bool} {k : X → ℕ}
    {keys out tape tails tags : X → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hx : ComputableInPolyTime keys input encBits)
    (ho : ComputableInPolyTime out input encBits)
    (ht : ComputableInPolyTime tape input encBits)
    (hl : ComputableInPolyTime tails input encBits)
    (hg : ComputableInPolyTime tags input encBits) :
    IsOraclePPTOn input encBits (fun a => nativeView D sid external R A B M I d (k a)
      (keys a) (out a) (tape a) (tails a) (tags a)) := by
  have hf : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun a : ℕ × List Bool => fetchMain D sid external a.1 a.2) := by
    let p := ComputableInPolyTime.fst encUnary encBits
    exact receiver_read_word_ppt D sid external (R.addressWidth.comp p) (R.answerWidth.comp p)
      (R.nativeWidth.comp p) (ComputableInPolyTime.snd _ _)
  let e1 := encProd input encBits
  let e2 := encProd e1 encBits
  let e3 := encProd e2 encBits
  let e4 := encProd e3 encBits
  let p1 := ComputableInPolyTime.fst input encBits
  let p2 := ComputableInPolyTime.fst e1 encBits
  let p3 := ComputableInPolyTime.fst e2 encBits
  let p4 := ComputableInPolyTime.fst e3 encBits
  let p5 := ComputableInPolyTime.fst e4 encBits
  let hp1 := hk.comp p1
  let hp2 := hp1.comp p2
  let hp3 := hp2.comp p3
  let hp4 := hp3.comp p4
  let hpack := tailPhase_lift (fetchMain D sid external) hf sid R A B M
    (width_pi htl (const 2)) w wa hk ht hx hl
  let hbind := receiver_read_word_ppt D sid external (R.addressWidth.comp hp1)
    (R.answerWidth.comp hp1) (w.digest.comp hp1)
    (place_lift sid .bind (R.addressWidth.comp hp1) (ComputableInPolyTime.snd input encBits))
  let hfirst := receiver_read_word_ppt D sid external (R.addressWidth.comp hp2)
    (R.answerWidth.comp hp2) (w.digest.comp hp2)
    (place_lift sid .first (R.addressWidth.comp hp2) (hx.comp (p1.comp p2)))
  let hchallenge := seed_after_read_ppt d hp3 hv hd
    (receiver_read_word_ppt D sid external (R.addressWidth.comp hp3)
      (R.answerWidth.comp hp3) (w.seed.comp hp3)
      (place_lift sid .challenge (R.addressWidth.comp hp3)
        (bitsAppend (ComputableInPolyTime.snd e2 encBits) ((ComputableInPolyTime.snd e1 encBits).comp p3))))
  let back := p1.comp (p2.comp (p3.comp p4))
  let htag := tagsPhase_lift (fetchMain D sid external) hf sid R A B I w wa hp4
    ((tapeSalt_lift w hk ht).comp back) (ComputableInPolyTime.snd e3 encBits) (hg.comp back)
  let origin := back.comp p5
  let hres := bitsAppend (hx.comp origin)
    (bitsAppend ((ComputableInPolyTime.snd input encBits).comp (p2.comp (p3.comp (p4.comp p5))))
      (bitsAppend ((ComputableInPolyTime.snd e1 encBits).comp (p3.comp (p4.comp p5)))
        (bitsAppend ((ComputableInPolyTime.snd e3 encBits).comp p5)
          (bitsAppend (ComputableInPolyTime.snd e4 encBits)
            (bitsAppend (ho.comp origin) ((tapeOutSalt_lift w hk ht).comp origin))))))
  simp only [nativeView,bind_pure_comp]
  exact hpack.bind_with (hbind.bind_with (hfirst.bind_with (hchallenge.bind_with
    (htag.map_with (f := fun a y => keys a.1.1.1.1 ++ (a.1.1.1.2 ++ (a.1.1.2 ++
      (a.2 ++ (y ++ (out a.1.1.1.1 ++ tapeOutSalt (T (k a.1.1.1.1)) (tape a.1.1.1.1))))))) hres))))

end EchoOT.BatchOT.Global.M6PassiveQPT
