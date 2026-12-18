import QromOT.Grouped.Certified.Compile.Programs.ReplyAux.Tags

/-! # X1p2b: the compiled tag reads and the last step of the reply

* `ReplyAux.tags`: the nested gather of the tag reads, by `Compiled.gather₂` with the canonical
  orders `finEnum (count k)` and `finEnum 2` (`hF.fin`); the body is one compiled `.tag` fetch
  over the index extended by both positions, at the address `tagInput`.
* `ReplyAux.tail`: `let δ := …; let tags ← …; return ((L, tags), δ)` with output code
  `(Wire.response k).prod (bitsCode (label k))`, by `Compiled.map`. The word of the gathered tags
  is the word of `(zmod2Code.pi 2).pi (count k)` (`tagsCode_word`), the tag part of
  `Wire.response`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → ixWord
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_lift indexWidth)
open QromOT.BatchOT.Global.HonestQPTField renaming branch → headBit
open QromOT.BatchOT.Global.HonestQPTField (branch_lift)
open FS.Growing FourWay
open FourWay.LinearWord (lamWord lamWord_ppt deltaWord deltaWord_ppt deltaWord_exact colMixWord
  colMixWord_ppt labelsCode)

/-! ### The word of the gathered tags -/

/-- A tuple over `Fin m` transported along `finEnum m` has the word of the plain tuple. -/
theorem word_finEnum {X : Type} (c : BitCode X) (m : ℕ) (f : Fin m → X) :
    word ((c.pi (Fintype.card (Fin m))).transfer (Equiv.arrowCongr (finEnum m) (Equiv.refl X))) f =
      word (c.pi m) f := by
  rw [Wire.word_transfer, word_pi, word_pi, List.ofFn_congr (Fintype.card_fin m)]
  simp [Equiv.arrowCongr, finEnum]

/-- The output code of the tag gather. -/
abbrev tagsCode (k : ℕ) : BitCode ((batch k).Check → ZMod 2 → (shape k).Answer .tag) :=
  ((((answerCode k .tag).pi (Fintype.card (ZMod 2))).transfer
      (Equiv.arrowCongr (finEnum 2) (Equiv.refl _))).pi (Fintype.card (batch k).Check)).transfer
    (Equiv.arrowCongr (finEnum (count k)) (Equiv.refl _))

theorem tagsCode_word (k : ℕ) (t : (batch k).Check → ZMod 2 → (shape k).Answer .tag) :
    word (tagsCode k) t = word ((zmod2Code.pi 2).pi (count k)) t := by
  refine (word_finEnum (((answerCode k .tag).pi (Fintype.card (ZMod 2))).transfer
    (Equiv.arrowCongr (finEnum 2) (Equiv.refl _))) (count k) t).trans ?_
  rw [word_pi, word_pi]
  congr 1

/-- The word of the reply output from the body word, the tag word and the difference program. -/
theorem tail_word (k : ℕ) (L : (shape k).Body)
    (t : (batch k).Check → ZMod 2 → (shape k).Answer .tag) (s : (shape k).Sender)
    (v : (shape k).Answer .tweak) :
    (word (Wire.body k) L ++ word (tagsCode k) t) ++
        deltaWord (word (Sample.diffCode k) s.difference) (word (answerCode k .tweak) v) =
      word ((Wire.response k).prod (bitsCode (label k))) ((L, t), tagDelta k s v) := by
  have h1 := tagsCode_word k t
  have h2 := deltaWord_exact k s.difference v
  have h3 := word_prod ((Wire.body k).prod ((zmod2Code.pi 2).pi (count k))) (bitsCode (label k))
    ((L, t), tagDelta k s v)
  have h4 := word_prod (Wire.body k) ((zmod2Code.pi 2).pi (count k)) (L, t)
  rw [h1, h2]
  exact (h3.trans (congrArg (· ++ _) h4)).symm

/-! ### The compiled tags -/

section Tags
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (ρ : (a : α) → (shape (κ a)).Answer .challenge)
  (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits)
  (v : (a : α) → (shape (κ a)).Answer .tweak)
  (hv : ComputableInPolyTime (fun a => word (answerCode (κ a) .tweak) (v a)) i encBits)
  (A : (a : α) → (shape (κ a)).Answer .check)
  (hA : ComputableInPolyTime (fun a => word (answerCode (κ a) .check) (A a)) i encBits)

theorem pr_ppt : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.1.1)
    (encProd (encProd i encUnary) encUnary) i :=
  (ComputableInPolyTime.fst i encUnary).comp (ComputableInPolyTime.fst _ encUnary)

/-- The address of the tag read at the outer position `j` and the inner position `j'`. -/
def tagInput (a : α) (j j' : ℕ) : (shape (κ a)).Input .tag :=
  ((s a).salt, ρ a, checkAt (κ a) j, bitAt j',
    lam (batch (κ a)).π (tagDelta (κ a) (s a) (v a)) (bitAt j')
      (mix ((batch (κ a)).column (A a) (checkAt (κ a) j)) (s a).base))

include hκ hs hρ hv hA in
theorem tagInput_ppt :
    ComputableInPolyTime (fun b : (α × ℕ) × ℕ =>
      word (inputCode (κ b.1.1) .tag) (tagInput s ρ v A b.1.1 b.1.2 b.2))
      (encProd (encProd i encUnary) encUnary) encBits := by
  have hp := pr_ppt (i := i)
  have hk := hκ.comp hp
  have hj : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.1.2)
      (encProd (encProd i encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd i encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hj' : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.2)
      (encProd (encProd i encUnary) encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hc := Wire.count_ppt.comp hk
  have hjm := ComputableInPolyTime.unary_mod' hj hc
  have hbm := ComputableInPolyTime.unary_mod' hj' (ComputableInPolyTime.const 2)
  have hbit := index_lift (ComputableInPolyTime.const 1) hbm
  have e : (fun b : (α × ℕ) × ℕ =>
      word (inputCode (κ b.1.1) .tag) (tagInput s ρ v A b.1.1 b.1.2 b.2)) = fun b : (α × ℕ) × ℕ =>
      word (bitsCode (2 * κ b.1.1)) (s b.1.1).salt ++
        (word (answerCode (κ b.1.1) .challenge) (ρ b.1.1) ++
        (ixWord (Nat.clog 2 (count (κ b.1.1))) (b.1.2 % count (κ b.1.1)) ++
        (ixWord 1 (b.2 % 2) ++
          lamWord (deltaWord (word (Sample.diffCode (κ b.1.1)) (s b.1.1).difference)
              (word (answerCode (κ b.1.1) .tweak) (v b.1.1)))
            (headBit (ixWord 1 (b.2 % 2)))
            (colMixWord (κ b.1.1) (word (answerCode (κ b.1.1) .check) (A b.1.1))
              (b.1.2 % count (κ b.1.1)) (word (labelsCode (κ b.1.1)) (s b.1.1).base))))) := by
    funext b
    rw [tagInput_word]
    have h1 := checkAt_word (κ b.1.1) b.1.2
    have h2 := bitAt_word b.2
    have h3 := tagLabel_word (κ b.1.1) (s b.1.1) (v b.1.1) (A b.1.1) b.1.2 b.2
    exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg₂ (· ++ ·) h1 (congrArg₂ (· ++ ·) h2 h3)))
  rw [e]
  exact ComputableInPolyTime.bitsAppend ((salt_ppt hκ s hs).comp hp)
    (ComputableInPolyTime.bitsAppend (hρ.comp hp)
      (ComputableInPolyTime.bitsAppend (index_lift (indexWidth hc) hjm)
        (ComputableInPolyTime.bitsAppend hbit
          (lamWord_ppt (deltaWord_ppt ((difference_ppt hκ s hs).comp hp) (hv.comp hp))
            (branch_lift hbit)
            (colMixWord_ppt hk (hA.comp hp) hjm ((base_ppt hκ s hs).comp hp))))))

include hκ in
theorem card_check_ppt :
    ComputableInPolyTime (fun a => Fintype.card (batch (κ a)).Check) i encUnary := by
  have e : (fun a => Fintype.card (batch (κ a)).Check) = fun a => count (κ a) :=
    funext fun a => Fintype.card_fin (count (κ a))
  rw [e]
  exact Wire.count_ppt.comp hκ

/-- **The tag reads, compiled.** -/
def tags :
    Compiled F (fun a => tagsCode (κ a))
      (fun a => Reads.gather (shape (κ a)).enumCheck fun j => Reads.gather Reads.bitEnum fun b =>
        tagRead (κ a) (s a) (ρ a) (A a) (tagDelta (κ a) (s a) (v a)) j b) :=
  Compiled.gather₂ F (ι := fun a => (batch (κ a)).Check) (ι' := fun _ => ZMod 2)
    (card_check_ppt hκ) (ComputableInPolyTime.const _)
    (fun a => finEnum (count (κ a))) (fun _ => finEnum 2) (fun _ => hF.fin _) (fun _ => hF.fin 2)
    (fun a => answerCode (κ a) .tag) ((answerWidth .tag).comp hκ)
    (fun a j b => tagRead (κ a) (s a) (ρ a) (A a) (tagDelta (κ a) (s a) (v a)) j b)
    (fun a j j' => tagAt (κ a) (s a) (ρ a) (A a) (tagDelta (κ a) (s a) (v a)) j j')
    (fun _ _ _ => NoSample.fetch _ _ _)
    (fun a j j' => by
      have h1 : checkAt (κ a) j = (finEnum (count (κ a))).symm j :=
        Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq j.isLt (Fintype.card_fin _)))
      have h2 : bitAt j' = (finEnum 2).symm j' :=
        Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq j'.isLt (Fintype.card_fin _)))
      simp only [tagAt, h1, h2]; rfl)
    (Compiled.fetch (F.comap (encProd (encProd i encUnary) encUnary) (fun b => b.1.1) pr_ppt)
      (hκ.comp pr_ppt) .tag (fun b => tagInput s ρ v A b.1.1 b.1.2 b.2)
      (tagInput_ppt hκ s hs ρ hρ v hv A hA))

/-- **The last step of the reply**, compiled: the tag reads, then the response `(L, tags)` and the
difference `δ`. -/
def tail (L : (a : α) → (shape (κ a)).Body)
    (hL : ComputableInPolyTime (fun a => word (Wire.body (κ a)) (L a)) i encBits) :
    Compiled F (fun a => (Wire.response (κ a)).prod (bitsCode (label (κ a))))
      (fun a => do
        let δ := tagDelta (κ a) (s a) (v a)
        let tags ← Reads.gather (shape (κ a)).enumCheck fun j => Reads.gather Reads.bitEnum fun b =>
          tagRead (κ a) (s a) (ρ a) (A a) δ j b
        return ((L a, tags), δ)) :=
  Compiled.ofEq F
    (Compiled.map F (tags F hF hκ s hs ρ hρ v hv A hA)
      (fun a t => ((L a, t), tagDelta (κ a) (s a) (v a)))
      (fun x => (word (Wire.body (κ x.1)) (L x.1) ++ x.2) ++
        deltaWord (word (Sample.diffCode (κ x.1)) (s x.1).difference)
          (word (answerCode (κ x.1) .tweak) (v x.1)))
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (hL.comp (ComputableInPolyTime.fst i encBits))
          (ComputableInPolyTime.snd i encBits))
        (deltaWord_ppt ((difference_ppt hκ s hs).comp (ComputableInPolyTime.fst i encBits))
          (hv.comp (ComputableInPolyTime.fst i encBits))))
      (fun a t => tail_word (κ a) (L a) t (s a) (v a)))
    (fun a => (bind_pure_comp (fun t => ((L a, t), tagDelta (κ a) (s a) (v a))) _).symm)

end Tags

end QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
