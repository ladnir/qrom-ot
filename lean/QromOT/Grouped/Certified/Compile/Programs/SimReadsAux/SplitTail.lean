import QromOT.Grouped.Certified.Compile.Programs.ReplyAux.Tail
import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Selected

/-! # X1s1: the known tags of the split response

The last part of `Reads.split s k h noise` (the simulated response for a corrupt receiver): with
the body `L`, the challenge `ρ` and the check answer `A` in hand,

```
let known ← gather fun j => let z := mix (P.column A j) s.base; fetch .tag (s.salt, ρ, j, P.π z, z)
return (L, fun j b => if b = P.π (mix (P.column A j) s.base) then known j else noise j)
```

compiled (`SimReadsAux.splitTail`) for every fetcher with the orders: the gather over
`Check = Fin (count k)` (`finEnum`, reading at `ReplyAux.checkAt k j`), then the response word
`Wire.response k`: the body word, then per check the two tag bits, the known tag at the slot
`P.π z` and the noise bit at the other slot (`knownTagsWord`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → ixWord
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_lift indexWidth)
open FS.Growing FourWay
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open FourWay.LinearWord (colMixWord colMixWord_ppt colMixWord_exact labelsCode piBit piBit_ppt
  piBit_exact piWord piWord_ppt piWord_exact word_bits)
open FourWay.LayoutKernel (bit_word)
open ReplyAux (checkAt checkAt_word tagInput_word salt_ppt base_ppt word_finEnum card_check_ppt)

/-! ### The reads -/

/-- One known-tag read. -/
abbrev knownRead (k : ℕ) (s : (shape k).Sender) (ρ : (shape k).Answer .challenge)
    (A : (shape k).Answer .check) (j : (batch k).Check) : (shape k).Code ((shape k).Answer .tag) :=
  Reads.fetch (shape k) .tag (s.salt, ρ, j, (batch k).π (mix ((batch k).column A j) s.base),
    mix ((batch k).column A j) s.base)

/-- The known tags, then the response. -/
abbrev restTag (k : ℕ) (s : (shape k).Sender) (noise : (batch k).Check → ZMod 2)
    (L : (shape k).Body) (ρ : (shape k).Answer .challenge) (A : (shape k).Answer .check) :
    (shape k).Code (shape k).Response :=
  Reads.gather (shape k).enumCheck (knownRead k s ρ A) >>= fun known =>
    pure (L, fun j b => if b = (batch k).π (mix ((batch k).column A j) s.base) then known j
      else noise j)

/-- The address of the known-tag read at the position `j`. -/
def knownInput (k : ℕ) (s : (shape k).Sender) (ρ : (shape k).Answer .challenge)
    (A : (shape k).Answer .check) (j : ℕ) : (shape k).Input .tag :=
  (s.salt, ρ, checkAt k j, (batch k).π (mix ((batch k).column A (checkAt k j)) s.base),
    mix ((batch k).column A (checkAt k j)) s.base)

theorem knownInput_word (k : ℕ) (s : (shape k).Sender) (ρ : (shape k).Answer .challenge)
    (A : (shape k).Answer .check) (j : ℕ) :
    word (inputCode k .tag) (knownInput k s ρ A j) =
      word (bitsCode (2 * k)) s.salt ++ (word (answerCode k .challenge) ρ ++
        (ixWord (Nat.clog 2 (count k)) (j % count k) ++
          (piWord (colMixWord k (word (answerCode k .check) A) (j % count k)
              (word (labelsCode k) s.base)) ++
            colMixWord k (word (answerCode k .check) A) (j % count k)
              (word (labelsCode k) s.base)))) := by
  have h := colMixWord_exact k A (checkAt k j) s.base
  have h1 : (checkAt k j).val = j % count k := rfl
  rw [h1] at h
  rw [tagInput_word, ← checkAt_word, h, piWord_exact]
  rfl

/-! ### The response word -/

theorem bits_getD {m : ℕ} (x : Bits m) (j : Fin m) :
    (word (bitsCode m) x).getD j.val false = branchBit (x j) := by
  rw [word_bits, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]

/-- The tag bits of the response from the check answer, the base labels, the noise word and
the known-tag word. -/
def knownTagsWord (k : ℕ) (Aw basew nw tw : List Bool) : List Bool :=
  (List.range (count k)).flatMap fun j =>
    (if piBit (colMixWord k Aw j basew) then [nw.getD j false] else [tw.getD j false]) ++
    (if piBit (colMixWord k Aw j basew) then [tw.getD j false] else [nw.getD j false])

theorem knownTagsWord_exact (k : ℕ) (s : (shape k).Sender) (A : (shape k).Answer .check)
    (noise : (batch k).Check → ZMod 2) (t : (batch k).Check → (shape k).Answer .tag) :
    knownTagsWord k (word (answerCode k .check) A) (word (labelsCode k) s.base)
        (word (bitsCode (count k)) noise) (word (bitsCode (count k)) t) =
      word ((zmod2Code.pi 2).pi (count k))
        (fun j b => if b = (batch k).π (mix ((batch k).column A j) s.base) then t j
          else noise j) := by
  unfold knownTagsWord
  refine PayloadAux.pi_flatMap (zmod2Code.pi 2) _ _ fun j => ?_
  have hp : piBit (colMixWord k (word (answerCode k .check) A) j.val (word (labelsCode k) s.base)) =
      branchBit ((batch k).π (mix ((batch k).column A j) s.base)) := by
    rw [colMixWord_exact, piBit_exact]
  have hn := bits_getD noise j
  have ht := bits_getD t j
  rw [hp, hn, ht, ← LinearWord.word_zmod2, ← LinearWord.word_zmod2]
  exact sel_two zmod2Code _ (t j) (noise j)

theorem knownTagsWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ}
    {Aw basew nw tw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hA : ComputableInPolyTime Aw e encBits)
    (hbase : ComputableInPolyTime basew e encBits) (hn : ComputableInPolyTime nw e encBits)
    (ht : ComputableInPolyTime tw e encBits) :
    ComputableInPolyTime (fun x => knownTagsWord (k x) (Aw x) (basew x) (nw x) (tw x)) e
      encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have hpi := piBit_ppt (colMixWord_ppt (hk.comp p) (hA.comp p) j (hbase.comp p))
  have hnb := ComputableInPolyTime.bitsCons (ComputableInPolyTime.bitsGetDWithInput (hn.comp p) j
    false) (ComputableInPolyTime.const [])
  have htb := ComputableInPolyTime.bitsCons (ComputableInPolyTime.bitsGetDWithInput (ht.comp p) j
    false) (ComputableInPolyTime.const [])
  exact (PayloadAux.loop_ppt (Wire.count_ppt.comp hk)
    (ComputableInPolyTime.bitsAppend (hpi.ite hnb htb) (hpi.ite htb hnb))).of_enc_eq fun _ => rfl

/-- **The word of the split response** from the body word and the gathered known tags. -/
theorem splitTail_word (k : ℕ) (s : (shape k).Sender) (A : (shape k).Answer .check)
    (noise : (batch k).Check → ZMod 2) (L : (shape k).Body)
    (t : (batch k).Check → (shape k).Answer .tag) :
    word (Wire.body k) L ++ knownTagsWord k (word (answerCode k .check) A)
        (word (labelsCode k) s.base) (word (bitsCode (count k)) noise)
        (word (((answerCode k .tag).pi (Fintype.card (batch k).Check)).transfer
          (Equiv.arrowCongr (finEnum (count k)) (Equiv.refl _))) t) =
      word (Wire.response k) (L, fun j b =>
        if b = (batch k).π (mix ((batch k).column A j) s.base) then t j else noise j) := by
  have hw : word (((answerCode k .tag).pi (Fintype.card (batch k).Check)).transfer
      (Equiv.arrowCongr (finEnum (count k)) (Equiv.refl _))) t = word (bitsCode (count k)) t :=
    word_finEnum (answerCode k .tag) (count k) t
  rw [hw, knownTagsWord_exact]
  exact (word_prod (Wire.body k) ((zmod2Code.pi 2).pi (count k)) (L, fun j b =>
    if b = (batch k).π (mix ((batch k).column A j) s.base) then t j else noise j)).symm

/-! ### The compiled tail -/

section Tail
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (noise : (a : α) → (batch (κ a)).Check → ZMod 2)
  (hnoise : ComputableInPolyTime (fun a => word (bitsCode (count (κ a))) (noise a)) i encBits)
  (L : (a : α) → (shape (κ a)).Body)
  (hL : ComputableInPolyTime (fun a => word (Wire.body (κ a)) (L a)) i encBits)
  (ρ : (a : α) → (shape (κ a)).Answer .challenge)
  (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits)
  (A : (a : α) → (shape (κ a)).Answer .check)
  (hA : ComputableInPolyTime (fun a => word (answerCode (κ a) .check) (A a)) i encBits)

include hκ hs hρ hA in
theorem knownInput_ppt :
    ComputableInPolyTime (fun b : α × ℕ =>
      word (inputCode (κ b.1) .tag) (knownInput (κ b.1) (s b.1) (ρ b.1) (A b.1) b.2))
      (encProd i encUnary) encBits := by
  have hp := ComputableInPolyTime.fst i encUnary
  have hk := hκ.comp hp
  have hj := ComputableInPolyTime.snd i encUnary
  have hc := Wire.count_ppt.comp hk
  have hjm := ComputableInPolyTime.unary_mod' hj hc
  have hmix := colMixWord_ppt hk (hA.comp hp) hjm ((base_ppt hκ s hs).comp hp)
  exact (ComputableInPolyTime.bitsAppend ((salt_ppt hκ s hs).comp hp)
    (ComputableInPolyTime.bitsAppend (hρ.comp hp)
      (ComputableInPolyTime.bitsAppend (index_lift (indexWidth hc) hjm)
        (ComputableInPolyTime.bitsAppend (piWord_ppt hmix) hmix)))).of_enc_eq fun b =>
    congrArg encBits (knownInput_word _ _ _ _ _)

/-- **The known-tag reads, compiled.** -/
def knownTags :
    Compiled F (fun a => ((answerCode (κ a) .tag).pi (Fintype.card (batch (κ a)).Check)).transfer
        (Equiv.arrowCongr (finEnum (count (κ a))) (Equiv.refl _)))
      (fun a => Reads.gather (shape (κ a)).enumCheck (knownRead (κ a) (s a) (ρ a) (A a))) :=
  Compiled.gather F (ι := fun a => (batch (κ a)).Check) (card_check_ppt hκ)
    (fun a => finEnum (count (κ a))) (fun _ => hF.fin _)
    (fun a => answerCode (κ a) .tag) ((answerWidth .tag).comp hκ)
    (fun a j => knownRead (κ a) (s a) (ρ a) (A a) j) (fun _ _ => NoSample.fetch _ _ _)
    (fun a j => knownRead (κ a) (s a) (ρ a) (A a) (checkAt (κ a) j))
    (fun a j => congrArg (knownRead (κ a) (s a) (ρ a) (A a))
      (Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq j.isLt (Fintype.card_fin _)))))
    (Compiled.fetch (F.comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (hκ.comp (ComputableInPolyTime.fst i encUnary)) .tag
      (fun b => knownInput (κ b.1) (s b.1) (ρ b.1) (A b.1) b.2)
      (knownInput_ppt hκ s hs ρ hρ A hA))

/-- **The last step of the split response, compiled.** -/
def splitTail :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => restTag (κ a) (s a) (noise a) (L a) (ρ a) (A a)) :=
  have hk₁ := hκ.comp (ComputableInPolyTime.fst i encBits)
  have hL₁ := hL.comp (ComputableInPolyTime.fst i encBits)
  have hA₁ := hA.comp (ComputableInPolyTime.fst i encBits)
  have hb₁ := (base_ppt hκ s hs).comp (ComputableInPolyTime.fst i encBits)
  have hn₁ := hnoise.comp (ComputableInPolyTime.fst i encBits)
  Compiled.ofEq F
    (Compiled.map F (knownTags F hF hκ s hs ρ hρ A hA)
      (fun a t => (L a, fun j b => if b = (batch (κ a)).π (mix ((batch (κ a)).column (A a) j)
        (s a).base) then t j else noise a j))
      (fun y => word (Wire.body (κ y.1)) (L y.1) ++
        knownTagsWord (κ y.1) (word (answerCode (κ y.1) .check) (A y.1))
          (word (labelsCode (κ y.1)) (s y.1).base) (word (bitsCode (count (κ y.1))) (noise y.1)) y.2)
      (ComputableInPolyTime.bitsAppend hL₁
        (knownTagsWord_ppt hk₁ hA₁ hb₁ hn₁ (ComputableInPolyTime.snd i encBits)))
      (fun a t => splitTail_word (κ a) (s a) (A a) (noise a) (L a) t))
    (fun a => (bind_pure_comp (fun t : (batch (κ a)).Check → (shape (κ a)).Answer .tag =>
      ((L a, fun j b => if b = (batch (κ a)).π (mix ((batch (κ a)).column (A a) j) (s a).base)
        then t j else noise a j) : (shape (κ a)).Response)) _).symm)

end Tail

end QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
