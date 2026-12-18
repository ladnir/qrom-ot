import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Entry

/-! # X5b (patch): the patch word of the boot

The patch word `encList (setupEntry k) (honestPatch …)` is three loops (`patchW`): the outer
entries and the inner entries over the groups and the four branches, then the matrix entries over
the groups.

* `patchW_exact`: on the tape's words, `patchW` is the patch word of `patchEntries`.
* `patchW_ppt`: `patchW` is polynomial time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open Cslib.BitString (listRow)
open FourWay.LayoutKernel (blockWord blockWord_ppt branchIndex_ppt viewWord_ppt)
open FourWay.LinearWord (addWord_ppt)
open FS.Seeded FS.Growing Gate HonestSlotMachine SenderMachine TapeCode BodyAux

/-! ### Polynomial time of the entries -/

section Ppt
variable {I : Type} {e : I ↪ List Bool}

theorem ite_ppt {β : Type} {encB : β ↪ List Bool} {p : I → Prop} [DecidablePred p]
    {f g : I → β} (hp : ComputableInPolyTime (fun x => decide (p x)) e encBool)
    (hf : ComputableInPolyTime f e encB) (hg : ComputableInPolyTime g e encB) :
    ComputableInPolyTime (fun x => if p x then f x else g x) e encB :=
  (ComputableInPolyTime.ite hp hf hg).of_enc_eq fun x => by simp only [decide_eq_true_eq]

variable {k : I → ℕ} {kw cl rw mw cw : I → List Bool} {j j' : I → ℕ}

theorem gwAt_ppt (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => gwAt (k x) (j x)) e encBits := groupAt_ppt hk hj

theorem dwAt_ppt (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => dwAt (j x)) e encBits := digitAt_ppt hj

theorem swapW_ppt {c a : I → List Bool} (hc : ComputableInPolyTime c e encBits)
    (ha : ComputableInPolyTime a e encBits) :
    ComputableInPolyTime (fun x => swapW (c x) (a x)) e encBits :=
  ite_ppt (decide_eq' ha (const _)) hc (ite_ppt (decide_eq' ha hc) (const _) ha)

theorem choiceW_ppt (hk : ComputableInPolyTime k e encUnary) (hrw : ComputableInPolyTime rw e encBits)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => choiceW (k x) (rw x) (j x)) e encBits :=
  blockWord_ppt (const 2) hj (bitsTakeWithInput hrw (unary_mul' (const 2) (n_ppt.comp hk)))

theorem chKeyW_ppt (hk : ComputableInPolyTime k e encUnary) (hcw : ComputableInPolyTime cw e encBits)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => chKeyW (k x) (cw x) (j x)) e encBits :=
  normWord_ppt (keySize_ppt.comp hk) (bitsDropWithInput
    (bitsRowWithInput (rowSize_ppt hk) hj hcw) (aSize_ppt.comp hk))

theorem chMatW_ppt (hk : ComputableInPolyTime k e encUnary) (hcw : ComputableInPolyTime cw e encBits)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => chMatW (k x) (cw x) (j x)) e encBits :=
  normWord_ppt (aSize_ppt.comp hk) (bitsRowWithInput (rowSize_ppt hk) hj hcw)

theorem colKeyW_ppt {bw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hcl : ComputableInPolyTime cl e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hbw : ComputableInPolyTime bw e encBits) :
    ComputableInPolyTime (fun x => colKeyW (k x) (cl x) (j x) (bw x)) e encBits :=
  blockWord_ppt (keySize_ppt.comp hk) hj (blockWord_ppt
    (unary_mul' (n_ppt.comp hk) (keySize_ppt.comp hk)) (branchIndex_ppt hbw) hcl)

theorem keyW_ppt {aw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hcl : ComputableInPolyTime cl e encBits) (hrw : ComputableInPolyTime rw e encBits)
    (hcw : ComputableInPolyTime cw e encBits) (hj : ComputableInPolyTime j e encUnary)
    (haw : ComputableInPolyTime aw e encBits) :
    ComputableInPolyTime (fun x => keyW (k x) (cl x) (rw x) (cw x) (j x) (aw x)) e encBits := by
  have hs := swapW_ppt (choiceW_ppt hk hrw hj) haw
  exact ite_ppt (decide_eq' hs (const _)) (chKeyW_ppt hk hcw hj) (colKeyW_ppt hk hcl hj hs)

theorem zW_ppt {dw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hmw : ComputableInPolyTime mw e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hdw : ComputableInPolyTime dw e encBits) :
    ComputableInPolyTime (fun x => zW (k x) (mw x) (j x) (dw x)) e encBits :=
  blockWord_ppt (unary_mul' (n_ppt.comp hk) (const 2)) (branchIndex_ppt hdw)
    (blockWord_ppt (unary_mul' (const 4) (unary_mul' (n_ppt.comp hk) (const 2))) hj hmw)

theorem outerEntryW_ppt (hk : ComputableInPolyTime k e encUnary)
    (hkw : ComputableInPolyTime kw e encBits) (hcl : ComputableInPolyTime cl e encBits)
    (hrw : ComputableInPolyTime rw e encBits) (hmw : ComputableInPolyTime mw e encBits)
    (hcw : ComputableInPolyTime cw e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hj' : ComputableInPolyTime j' e encUnary) :
    ComputableInPolyTime (fun x => outerEntryW (k x) (kw x) (cl x) (rw x) (mw x) (cw x) (j x)
      (j' x)) e encBits := by
  have hg := gwAt_ppt hk hj
  have hd := dwAt_ppt hj'
  exact entryWord_ppt .outer hk (bitsAppend hg (bitsAppend hd (zW_ppt hk hmw hj hd)))
    (keyOutWord_ppt hk hkw hg (keyW_ppt hk hcl hrw hcw hj hd))

theorem innerEntryW_ppt (hk : ComputableInPolyTime k e encUnary)
    (hkw : ComputableInPolyTime kw e encBits) (hmw : ComputableInPolyTime mw e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hj' : ComputableInPolyTime j' e encUnary) :
    ComputableInPolyTime (fun x => innerEntryW (k x) (kw x) (mw x) (j x) (j' x)) e encBits := by
  have hg := gwAt_ppt hk hj
  have hd := dwAt_ppt hj'
  exact entryWord_ppt .inner hk (innerInWord_ppt hk hkw hg hd)
    (addWord_ppt (bitsDropWithInput (viewWord_ppt.comp (hk.prod (hd.prod
      (bitsDropWithInput (packetWord_ppt hk hkw hg) (keySize_ppt.comp hk)))))
      (unary_mul' (n_ppt.comp hk) (const 2))) (zW_ppt hk hmw hj hd))

theorem matrixEntryW_ppt (hk : ComputableInPolyTime k e encUnary)
    (hcw : ComputableInPolyTime cw e encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => matrixEntryW (k x) (cw x) (j x)) e encBits :=
  entryWord_ppt .matrix hk (gwAt_ppt hk hj) (chMatW_ppt hk hcw hj)

end Ppt

/-! ### The patch word -/

/-- **The patch word**: outer entries, inner entries (groups, then branches), matrix entries. -/
def patchW (k : ℕ) (kw cl rw mw cw : List Bool) : List Bool :=
  ((List.range (n k)).flatMap fun j => (List.range 4).flatMap fun j' =>
      delimit (outerEntryW k kw cl rw mw cw j j')) ++
    ((List.range (n k)).flatMap fun j => (List.range 4).flatMap fun j' =>
      delimit (innerEntryW k kw mw j j')) ++
    (List.range (n k)).flatMap fun j => delimit (matrixEntryW k cw j)

theorem patchW_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {kw cl rw mw cw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hkw : ComputableInPolyTime kw e encBits)
    (hcl : ComputableInPolyTime cl e encBits) (hrw : ComputableInPolyTime rw e encBits)
    (hmw : ComputableInPolyTime mw e encBits) (hcw : ComputableInPolyTime cw e encBits) :
    ComputableInPolyTime (fun x => patchW (k x) (kw x) (cl x) (rw x) (mw x) (cw x)) e encBits := by
  have h1 := fst e encUnary
  have h2 := fst (encProd e encUnary) encUnary
  have hk1 := hk.comp h1
  have hk2 := hk1.comp h2
  have hj2 := (snd e encUnary).comp h2
  have hj'2 := snd (encProd e encUnary) encUnary
  have ho := loop_ppt (n_ppt.comp hk) (loop_ppt (const 4) (ComputableInPolyTime.delimit.comp
    (outerEntryW_ppt hk2 ((hkw.comp h1).comp h2) ((hcl.comp h1).comp h2) ((hrw.comp h1).comp h2)
      ((hmw.comp h1).comp h2) ((hcw.comp h1).comp h2) hj2 hj'2)))
  have hi := loop_ppt (n_ppt.comp hk) (loop_ppt (const 4) (ComputableInPolyTime.delimit.comp
    (innerEntryW_ppt hk2 ((hkw.comp h1).comp h2) ((hmw.comp h1).comp h2) hj2 hj'2)))
  have hm := loop_ppt (n_ppt.comp hk) (ComputableInPolyTime.delimit.comp
    (matrixEntryW_ppt hk1 (hcw.comp h1) (snd e encUnary)))
  exact bitsAppend (bitsAppend ho hi) hm

/-! ### Exactness -/

theorem map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem flatMap_finRange {β : Type} (m : ℕ) (f : Fin m → List β) (h : ℕ → List β)
    (hf : ∀ t : Fin m, h t = f t) : (List.finRange m).flatMap f = (List.range m).flatMap h := by
  rw [← map_val_finRange, List.flatMap_map]
  exact congrArg (fun F => List.flatMap F (List.finRange m)) (funext fun t => (hf t).symm)

theorem flatMap_product {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α × β → List γ) :
    (l₁ ×ˢ l₂).flatMap f = l₁.flatMap fun a => l₂.flatMap fun b => f (a, b) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.product_cons, List.flatMap_append, List.flatMap_map, ih]; rfl

theorem encList_map {α β : Type} (enc : β ↪ List Bool) (l : List α) (f : α → β) :
    encList enc (l.map f) = l.flatMap fun a => delimit (enc (f a)) := by
  change (l.map f).flatMap (delimit ∘ enc) = _
  rw [List.flatMap_map]
  rfl

theorem flatMap_indexList {γ : Type} (k : ℕ) (f : (shape k).Index → List γ) (h : ℕ → ℕ → List γ)
    (hf : ∀ (g : Fin (n k)) (a : Layout.Digit), h g (digitEquiv a) = f (g, a)) :
    (indexList k).flatMap f =
      (List.range (n k)).flatMap fun j => (List.range 4).flatMap fun j' => h j j' := by
  rw [indexList, flatMap_product, rowList]
  refine flatMap_finRange _ _ _ fun g => ?_
  rw [digitList, List.flatMap_map]
  refine (flatMap_finRange _ _ _ fun t => ?_).symm
  have := hf g (digitEquiv.symm t)
  rw [Equiv.apply_symm_apply] at this
  exact this

/-- **The patch word on the tape's words** is the entry word list of the boot patch. -/
theorem patchW_exact (k : ℕ) (kf : (shape k).First) (x : (shape k).A → Switch.Column (shape k))
    (co : (shape k).A → Switch.Coin (shape k)) (r : (shape k).Receiver) (z : (shape k).Masks)
    (cw : List Bool) :
    patchW k (word (Wire.first k) kf) (word (columnsCode k) x) (word (receiverCode k) r)
        (word (masksCode k) z) cw =
      encList (setupEntry k) (patchEntries (rowList k) (indexList k) kf z (challengeOf k cw).1
        (patchKeys k x co r (challengeOf k cw))) := by
  rw [patchEntries, sliceEntries, sliceEntries, sliceEntries]
  change _ = List.flatMap (delimit ∘ setupEntry k) (_ ++ _ ++ _)
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map,
    List.flatMap_map, patchW]
  congr 1
  · congr 1
    · exact (flatMap_indexList k _ _ fun g a => by
        rw [Function.comp_apply, outerEntryW_exact k kf x co r z cw g a]).symm
    · exact (flatMap_indexList k _ _ fun g a => by
        rw [Function.comp_apply, innerEntryW_exact k kf z g a]).symm
  · rw [rowList]
    exact (flatMap_finRange _ _ _ fun g => by
      rw [Function.comp_apply, matrixEntryW_exact k cw g]).symm

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
