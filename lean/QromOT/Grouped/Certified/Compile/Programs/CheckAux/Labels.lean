import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Decrypt
import QromOT.Grouped.Certified.Compile.Kernel.Linear

/-! # X1p3: the combined labels, the tag inputs and the verdict of `check` on words

After the decryption gather, `check` forms the combined labels
`x p = y i j + S.bits (r.choice i) j • tweak v` (`(i, j) = S.coord.symm p`), the check
combinations `z j = mix (column A j) x`, reads one tag per check and accepts iff every tag of
the response at the slot `π (z j)` matches (`verdict`).

* `xWord`: the label vector in `labelsCode k`, a loop over the rows; the choice bit of row
  `t = 2 i + j` is bit `t` of the receiver tape (`xWord_exact`).
* `tagInWord`: the `.tag` input word at a check word (`tagInWord_exact`).
* `verdictWord`: the `option (labelsCode k)` word of the verdict (`verdictWord_exact`). Every
  ciphertext of `batch k` is well formed, so only the tag test is computed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (option option_width)
open QromOT.BatchOT.Global.CertifiedFixedCodec (senderOptionSome)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi option_none_word)
open FS.Growing FourWay
open QromOT.BatchOT.Global.RegevField (indexValue indexValue_ppt indexValue_fin)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi coord_symm_word coord_val getD_pi
  getD_grid pi_two_word bit_word bits_width')
open FourWay.LinearWord (labelsCode colMixWord colMixWord_ppt colMixWord_exact piBit piBit_ppt
  piBit_exact piWord piWord_ppt piWord_exact tweakWord tweakWord_ppt tweakWord_exact maskAddWord
  maskAddWord_ppt maskAddWord_exact word_zmod2)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

namespace CheckAux

/-! ### Typed pieces of `check` -/

/-- The combined labels. -/
def xOf {k : ℕ} (r : (shape k).Receiver) (y : (shape k).G → (shape k).I → (batch k).L)
    (v : (batch k).TweakVal) : (batch k).Row → (batch k).L := fun p =>
  y ((shape k).coord.symm p).1 ((shape k).coord.symm p).2 +
    (shape k).bits (r.choice ((shape k).coord.symm p).1) ((shape k).coord.symm p).2 •
      (batch k).tweak v

/-- The check combinations. -/
def zOf {k : ℕ} (A : (batch k).CheckVal) (x : (batch k).Row → (batch k).L) (j : (batch k).Check) :
    (batch k).L :=
  mix ((batch k).column A j) x

/-- The verdict of `check` from the read tags. -/
def verdict {k : ℕ} (R : (shape k).Response) (x : (batch k).Row → (batch k).L)
    (A : (batch k).CheckVal) (expected : (batch k).Check → ZMod 2) :
    Option ((batch k).Row → (batch k).L) :=
  if (∀ i a, (batch k).formatValid (R.1.2.2.2.1 i a) = true) ∧
      (∀ j, R.2 j ((batch k).π (zOf A x j)) = expected j) then some x else none

/-! ### Words of the response -/

theorem response_word (k : ℕ) (R : (shape k).Response) :
    word (Wire.response k) R = word (Wire.body k) R.1 ++ word ((zmod2Code.pi 2).pi (count k)) R.2 :=
  word_prod _ _ R

theorem response_body (k : ℕ) (R : (shape k).Response) :
    (word (Wire.response k) R).take (Wire.body k).width = word (Wire.body k) R.1 := by
  rw [response_word]
  exact List.take_left' (length_word _ _)

theorem response_salt (k : ℕ) (R : (shape k).Response) :
    (word (Wire.response k) R).take (2 * k) = word (bitsCode (2 * k)) R.1.1 := by
  rw [response_word, body_word, List.append_assoc]
  exact List.take_left' (by rw [length_word]; exact bits_width' _)

/-- The tag bit of check `j` at slot `b` in the response word. -/
def tagBitAt (k : ℕ) (Rw : List Bool) (j : ℕ) (b : Bool) : Bool :=
  Rw.getD ((Wire.body k).width + (2 * j + (if b then 1 else 0))) false

theorem tagBitAt_exact (k : ℕ) (R : (shape k).Response) (j : Fin (count k)) (c : ZMod 2) :
    tagBitAt k (word (Wire.response k) R) j (branchBit c) = branchBit (R.2 j c) := by
  unfold tagBitAt
  rw [response_word, List.getD_append_right _ _ _ _ (by rw [length_word]; omega), length_word,
    Nat.add_sub_cancel_left]
  have hc : (if branchBit c then 1 else 0) < (zmod2Code.pi 2).width := by
    fin_cases c <;> decide
  have h := getD_pi (zmod2Code.pi 2) R.2 j _ hc
  rw [show (zmod2Code.pi 2).width = 2 from rfl] at h
  rw [h, pi_two_word, word_zmod2, word_zmod2]
  fin_cases c <;> rfl

theorem expected_getD (k : ℕ) (ex : Fin (count k) → ZMod 2) (j : Fin (count k)) :
    (word (bitCode.pi (count k)) ex).getD j false = branchBit (ex j) := by
  have h := getD_pi bitCode ex j 0 (by decide)
  rw [show bitCode.width * (j : ℕ) + 0 = j by
    rw [show bitCode.width = 1 from rfl]; omega, bit_word] at h
  exact h

theorem beq_branch (a b : ZMod 2) : (branchBit a == branchBit b) = decide (a = b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-! ### The combined labels -/

/-- The label vector: input `(k, receiver tape, decrypted pairs, tweak answer)`. -/
def xWord (k : ℕ) (rw yw vw : List Bool) : List Bool :=
  (List.range (rawRows k)).flatMap fun t =>
    maskAddWord (blockWord (label k) t yw) (rw.getD t false) (tweakWord vw)

theorem rcv_getD (k : ℕ) (r : (shape k).Receiver) (t : Fin (rawRows k)) :
    (word (State.receiver k) r).getD t false =
      branchBit (r.choice ((shape k).coord.symm t).1 ((shape k).coord.symm t).2) := by
  have hlt : (t : ℕ) < (word (State.rcvChoice k) r.choice).length := by
    rw [rcvChoice_length]
    have := t.isLt
    change (t : ℕ) < n k + n k at this
    omega
  rw [receiver_word, getD_append_left _ _ _ hlt]
  have ht : (t : ℕ) = 2 * Fin.val (n := n k) ((shape k).coord.symm t).1 +
      Fin.val (n := 2) ((shape k).coord.symm t).2 := by
    rw [← coord_val, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [ht]
  exact getD_grid (N := n k) (m := 2) r.choice _ _

theorem xWord_exact (k : ℕ) (r : (shape k).Receiver) (y : (shape k).G → (shape k).I → (batch k).L)
    (v : (batch k).TweakVal) :
    xWord k (word (State.receiver k) r) (word (((batch k).labCode.pi 2).pi (n k)) y)
        (word (answerCode k .tweak) v) = word (labelsCode k) (xOf r y v) := by
  have hy := coord_symm_word (batch k).labCode k y
  unfold xWord
  rw [← hy]
  apply pi_flatMap
  intro t
  have hb : blockWord (label k) t (word ((batch k).labCode.pi (rawRows k))
      (fun p => y ((shape k).coord.symm p).1 ((shape k).coord.symm p).2)) =
        word (batch k).labCode (y ((shape k).coord.symm t).1 ((shape k).coord.symm t).2) := by
    have h := block_pi (batch k).labCode
      (fun p => y ((shape k).coord.symm p).1 ((shape k).coord.symm p).2) t
    rwa [show (batch k).labCode.width = label k from bits_width' _] at h
  rw [hb, rcv_getD, tweakWord_exact]
  exact maskAddWord_exact (m := label k) _ _ _

theorem xWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {rw yw vw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hr : ComputableInPolyTime rw e encBits)
    (hy : ComputableInPolyTime yw e encBits) (hv : ComputableInPolyTime vw e encBits) :
    ComputableInPolyTime (fun x => xWord (k x) (rw x) (yw x) (vw x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have t := ComputableInPolyTime.snd e encUnary
  exact loop_ppt (Wire.rawRows_ppt.comp hk)
    (f := fun q : I × ℕ => maskAddWord (blockWord (label (k q.1)) q.2 (yw q.1))
      ((rw q.1).getD q.2 false) (tweakWord (vw q.1)))
    (maskAddWord_ppt (blockWord_ppt (label_ppt.comp (hk.comp p)) t (hy.comp p))
      (bitsGetDWithInput (hr.comp p) t false) (tweakWord_ppt (hv.comp p)))

/-! ### The tag inputs -/

/-- The `.tag` input word: input `(k, response, seed answer, check answer, labels, check word)`. -/
def tagInWord (k : ℕ) (Rw ρw Aw xw cw : List Bool) : List Bool :=
  Rw.take (2 * k) ++ (ρw ++ (cw ++ (piWord (colMixWord k Aw (indexValue (count k) cw) xw) ++
    colMixWord k Aw (indexValue (count k) cw) xw)))

theorem tagInWord_exact (k : ℕ) (R : (shape k).Response) (ρ : (batch k).Seed)
    (A : (batch k).CheckVal) (x : (batch k).Row → (batch k).L) (j : Fin (count k)) :
    tagInWord k (word (Wire.response k) R) (word (answerCode k .challenge) ρ)
        (word (answerCode k .check) A) (word (labelsCode k) x) (word (checkIxCode k) j) =
      word (inputCode k .tag) (R.1.1, ρ, j, (batch k).π (zOf A x j), zOf A x j) := by
  have hj : indexValue (count k) (word (checkIxCode k) j) = j := indexValue_fin _ _ _ j
  unfold tagInWord
  rw [hj, response_salt, colMixWord_exact, piWord_exact]
  have h1 := word_prod (bitsCode (2 * k)) ((bitsCode (digestSize k)).prod ((checkIxCode k).prod
    (bitCode.prod (bitsCode (label k))))) (R.1.1, ρ, j, (batch k).π (zOf A x j), zOf A x j)
  have h2 := word_prod (bitsCode (digestSize k)) ((checkIxCode k).prod
    (bitCode.prod (bitsCode (label k)))) (ρ, j, (batch k).π (zOf A x j), zOf A x j)
  have h3 := word_prod (checkIxCode k) (bitCode.prod (bitsCode (label k)))
    (j, (batch k).π (zOf A x j), zOf A x j)
  have h4 := word_prod bitCode (bitsCode (label k)) ((batch k).π (zOf A x j), zOf A x j)
  exact (h1.trans (congrArg (_ ++ ·) (h2.trans (congrArg (_ ++ ·) (h3.trans
    (congrArg (_ ++ ·) h4)))))).symm

theorem tagInWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {Rw ρw Aw xw cw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hR : ComputableInPolyTime Rw e encBits)
    (hρ : ComputableInPolyTime ρw e encBits) (hA : ComputableInPolyTime Aw e encBits)
    (hx : ComputableInPolyTime xw e encBits) (hc : ComputableInPolyTime cw e encBits) :
    ComputableInPolyTime (fun q => tagInWord (k q) (Rw q) (ρw q) (Aw q) (xw q) (cw q)) e encBits := by
  have hz := colMixWord_ppt hk hA (indexValue_ppt (Wire.count_ppt.comp hk) hc) hx
  exact bitsAppend (bitsTakeWithInput hR (unary_mul' (const 2) hk))
    (bitsAppend hρ (bitsAppend hc (bitsAppend (piWord_ppt hz) hz)))

/-! ### The verdict -/

/-- The tag test over all checks: input `(k, response, check answer, labels, read tags)`. -/
def tagsOK (k : ℕ) (Rw Aw xw ew : List Bool) : Bool :=
  (List.range (count k)).all fun j =>
    tagBitAt k Rw j (piBit (colMixWord k Aw j xw)) == ew.getD j false

/-- The verdict word: the tag test, then the labels or the empty option. -/
def verdictWord (k : ℕ) (Rw Aw xw ew : List Bool) : List Bool :=
  if tagsOK k Rw Aw xw ew then true :: xw
  else List.replicate (1 + rawRows k * label k) false

theorem tagsOK_exact (k : ℕ) (R : (shape k).Response) (A : (batch k).CheckVal)
    (x : (batch k).Row → (batch k).L) (ex : Fin (count k) → ZMod 2) :
    tagsOK k (word (Wire.response k) R) (word (answerCode k .check) A) (word (labelsCode k) x)
        (word (bitCode.pi (count k)) ex) =
      decide (∀ j, R.2 j ((batch k).π (zOf A x j)) = ex j) := by
  apply Bool.eq_iff_iff.mpr
  rw [tagsOK, List.all_eq_true, decide_eq_true_eq]
  have key : ∀ j : Fin (count k), (tagBitAt k (word (Wire.response k) R) j
      (piBit (colMixWord k (word (answerCode k .check) A) j (word (labelsCode k) x))) ==
        (word (bitCode.pi (count k)) ex).getD j false) =
      decide (R.2 j ((batch k).π (zOf A x j)) = ex j) := by
    intro j
    rw [colMixWord_exact, piBit_exact, tagBitAt_exact, expected_getD, beq_branch]
    rfl
  constructor
  · intro h j
    let j' : Fin (count k) := j
    have hj := h j'.val (List.mem_range.mpr j'.isLt)
    rwa [key j', decide_eq_true_eq] at hj
  · intro h j hj
    have := key ⟨j, List.mem_range.mp hj⟩
    rw [this, decide_eq_true_eq]
    exact h _

theorem verdictWord_exact (k : ℕ) (R : (shape k).Response) (A : (batch k).CheckVal)
    (x : (batch k).Row → (batch k).L) (ex : Fin (count k) → ZMod 2) :
    verdictWord k (word (Wire.response k) R) (word (answerCode k .check) A)
        (word (labelsCode k) x) (word (bitCode.pi (count k)) ex) =
      word (option (labelsCode k)) (verdict R x A ex) := by
  unfold verdictWord verdict
  rw [tagsOK_exact]
  have hf : ∀ i a, (batch k).formatValid (R.1.2.2.2.1 i a) = true := fun _ _ => rfl
  by_cases h : ∀ j, R.2 j ((batch k).π (zOf A x j)) = ex j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hf, h⟩), senderOptionSome]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h h'.2)), option_none_word]
    congr 1
    change _ = 1 + rawRows k * (bitsCode (label k)).width
    rw [bits_width']

theorem verdictWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {Rw Aw xw ew : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hR : ComputableInPolyTime Rw e encBits)
    (hA : ComputableInPolyTime Aw e encBits) (hx : ComputableInPolyTime xw e encBits)
    (he : ComputableInPolyTime ew e encBits) :
    ComputableInPolyTime (fun q => verdictWord (k q) (Rw q) (Aw q) (xw q) (ew q)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have t := ComputableInPolyTime.snd e encUnary
  have hbeq : ComputableInPolyTime (fun b : Bool × Bool => b.1 == b.2)
      (encProd encBool encBool) encBool := of_finite _
  have hw : ComputableInPolyTime (fun q => (Wire.body (k q)).width) e encUnary :=
    Wire.width_body.comp hk
  have hz := colMixWord_ppt (hk.comp p) (hA.comp p) t (hx.comp p)
  have hbit : ComputableInPolyTime (fun q : I × ℕ =>
      tagBitAt (k q.1) (Rw q.1) q.2 (piBit (colMixWord (k q.1) (Aw q.1) q.2 (xw q.1)))) _ encBool :=
    bitsGetDWithInput (hR.comp p) (unary_add' (hw.comp p) (unary_add' (unary_mul' (const 2) t)
      ((piBit_ppt hz).ite (const 1) (const 0)))) false
  have hok : ComputableInPolyTime (fun q => tagsOK (k q) (Rw q) (Aw q) (xw q) (ew q)) e encBool :=
    allWithInput (ComputableInPolyTime.range.comp (Wire.count_ppt.comp hk))
      (hbeq.comp (hbit.prod (bitsGetDWithInput (he.comp p) t false)))
  exact hok.ite (bitsCons (const true) hx)
    ((bitsReplicate false).comp (unary_add' (const 1)
      (unary_mul' (Wire.rawRows_ppt.comp hk) (label_ppt.comp hk))))

end CheckAux

end QromOT.BatchOT.Grouped.Lattice.Certified
