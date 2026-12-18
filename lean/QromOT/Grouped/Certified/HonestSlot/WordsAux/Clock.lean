import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Live
import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Words

/-! # X5w (clock): the lazy clock on words

Every constructor of `PublicRun.Clock` carries the sender pairs and the receiver choice, as an
option or as a plain value. The **flat form** of a clock is its tag `ctag x : Fin 6` and the two
options `cM x`, `cB x` (`some` for the plain fields). On words (`clockCode`):

* `clkMake t mo bo`: the clock word with tag word `t` from the option words `mo`, `bo` (the
  plain fields of `corrected`, `sent`, `done` drop the presence bit; the padding is `0`, `1`, `2`
  zero bits);
* **`clock_word`**: `word (clockCode k) x = clkMake (tagWord (ctag x)) (word memPairs (cM x))
  (word memChoice (cB x))`;
* readers `clkTagW`, `clkMW`, `clkBW` (`clkTagW_word`, `clkMW_word`, `clkBW_word`);
* polynomial time of all three and of `clkMake` (`clkMake_ppt`, ...).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice)
open Wire (fields)
open PublicRun (Clock)

/-! ### Widths -/

/-- The width of a pairs word. -/
def pW (k : ℕ) : ℕ := (pairs (batch k) (fields k)).width

/-- The width of a choice word. -/
def cW (k : ℕ) : ℕ := (choice (batch k)).width

theorem memPairs_width (k : ℕ) : (State.memPairs k).width = pW k + 1 := by
  rw [State.memPairs, option_width, pW]; omega

theorem memChoice_width (k : ℕ) : (State.memChoice k).width = cW k + 1 := by
  rw [State.memChoice, option_width, cW]; omega

theorem pairs_width' (k : ℕ) : (pairs (batch k) (fields k)).width = pW k := rfl

theorem choice_width' (k : ℕ) : (choice (batch k)).width = cW k := rfl

theorem pW_ppt : ComputableInPolyTime pW encUnary encUnary := State.uniform_pairs.width

theorem cW_ppt : ComputableInPolyTime cW encUnary encUnary := State.uniform_choice.width

theorem tagWord_length6 (i : Fin 6) : (tagWord i).length = 3 := List.length_ofFn

theorem tagWord_eq6 : ∀ i j : Fin 6, decide (tagWord i = tagWord j) = decide (i = j) := by decide

/-! ### The flat form -/

section Flat
variable {k : ℕ}

/-- The tag of a clock. -/
def ctag : Clock (batch k) → Fin 6
  | .start .. => 0
  | .keys .. => 1
  | .replied .. => 2
  | .corrected .. => 3
  | .sent .. => 4
  | .done .. => 5

/-- The sender pairs of a clock. -/
def cM : Clock (batch k) → Option (batch k).Pairs
  | .start m _ | .keys m _ | .replied m _ | .corrected m _ => m
  | .sent m _ | .done m _ => some m

/-- The receiver choice of a clock. -/
def cB : Clock (batch k) → Option (batch k).Choice
  | .start _ b | .keys _ b | .replied _ b => b
  | .corrected _ b | .sent _ b | .done _ b => some b

end Flat

/-! ### The clock word -/

/-- The tag word is `sent` or `done` (plain pairs and choice). -/
def fixedTag (t : List Bool) : Bool :=
  decide (t = tagWord (4 : Fin 6)) || decide (t = tagWord (5 : Fin 6))

/-- The tag word is `corrected` (plain choice). -/
def chosenTag (t : List Bool) : Bool := decide (t = tagWord (3 : Fin 6))

theorem fixedTag_tag (i : Fin 6) : fixedTag (tagWord i) = (decide (i = 4) || decide (i = 5)) := by
  revert i; decide

theorem chosenTag_tag (i : Fin 6) : chosenTag (tagWord i) = decide (i = 3) := by
  revert i; decide

/-- **The clock word** from its tag word and the option words of its pairs and choice. -/
def clkMake (t mo bo : List Bool) : List Bool :=
  if fixedTag t then t ++ (mo.drop 1 ++ (bo.drop 1 ++ [false, false]))
  else if chosenTag t then t ++ (mo ++ (bo.drop 1 ++ [false]))
  else t ++ (mo ++ bo)

theorem openCode_width (k : ℕ) : (openCode k).width = (pW k + 1) + (cW k + 1) := by
  rw [openCode, BitCode.prod_width, memPairs_width, memChoice_width]

theorem chosenCode_width (k : ℕ) : (chosenCode k).width = (pW k + 1) + cW k := by
  rw [chosenCode, BitCode.prod_width, memPairs_width, choice_width']

theorem fixedCode_width (k : ℕ) : (fixedCode k).width = pW k + cW k := by
  rw [fixedCode, BitCode.prod_width, pairs_width', choice_width']

theorem clockFields_width (k : ℕ) (i : Fin 6) :
    (clockFields k i).width ≤ (pW k + 1) + (cW k + 1) := by
  have h0 := openCode_width k
  have h3 := chosenCode_width k
  have h4 := fixedCode_width k
  fin_cases i
  · exact h0.le
  · exact h0.le
  · exact h0.le
  · change (chosenCode k).width ≤ _; omega
  · change (fixedCode k).width ≤ _; omega
  · change (fixedCode k).width ≤ _; omega

theorem maxWidth_clock (k : ℕ) : maxWidth clockFields k = (pW k + 1) + (cW k + 1) := by
  refine le_antisymm (BitCode.supWidth_le _ _ fun i => clockFields_width k i) ?_
  have h := BitCode.le_supWidth (Equiv.refl (Fin 6)) (clockFields k) 0
  change _ ≤ BitCode.supWidth _ _ at h
  rw [show (clockFields k 0).width = (openCode k).width from rfl, openCode_width] at h
  exact h

private theorem some_word {X : Type} (c : BitCode X) (x : X) :
    word (option c) (some x) = true :: word c x := NetworkAux.opt_some c x

private theorem clock_tagged {k : ℕ} (i : Fin 6) (y : ClockField k i) :
    word (clockCode k) ((clockEquiv k).symm ⟨i, y⟩) =
      tagWord i ++ word (clockFields k i) y ++
        List.replicate (maxWidth clockFields k - (clockFields k i).width) false := by
  change word (BitCode.tagged (clockFields k)) (clockEquiv k ((clockEquiv k).symm ⟨i, y⟩)) = _
  rw [Equiv.apply_symm_apply]
  exact word_tagged (A := clockFields) k i y

private theorem open_make {k : ℕ} (i : Fin 6) (hi : i.val < 3) (mo bo : List Bool) :
    clkMake (tagWord i) mo bo = tagWord i ++ (mo ++ bo) := by
  have h4 : fixedTag (tagWord i) = false := by
    rw [fixedTag_tag]; revert i; decide
  have h3 : chosenTag (tagWord i) = false := by
    rw [chosenTag_tag]; revert i; decide
  rw [clkMake, h4, h3]
  rfl

/-- **The clock word in flat form.** -/
theorem clock_word {k : ℕ} (x : Clock (batch k)) :
    word (clockCode k) x = clkMake (tagWord (ctag x)) (word (State.memPairs k) (cM x))
      (word (State.memChoice k) (cB x)) := by
  have hpad : maxWidth clockFields k - (openCode k).width = 0 := by
    rw [maxWidth_clock, openCode_width, Nat.sub_self]
  rcases x with ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩
  · have h := clock_tagged (k := k) 0 (m, b)
    change _ = tagWord 0 ++ word (openCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (openCode k).width) false at h
    change word (clockCode k) (.start m b) = _ at h
    rw [h, hpad]
    change _ = clkMake (tagWord 0) (word (State.memPairs k) m) (word (State.memChoice k) b)
    rw [open_make (k := k) 0 (by decide), openCode, word_prod]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  · have h := clock_tagged (k := k) 1 (m, b)
    change _ = tagWord 1 ++ word (openCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (openCode k).width) false at h
    change word (clockCode k) (.keys m b) = _ at h
    rw [h, hpad]
    change _ = clkMake (tagWord 1) (word (State.memPairs k) m) (word (State.memChoice k) b)
    rw [open_make (k := k) 1 (by decide), openCode, word_prod]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  · have h := clock_tagged (k := k) 2 (m, b)
    change _ = tagWord 2 ++ word (openCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (openCode k).width) false at h
    change word (clockCode k) (.replied m b) = _ at h
    rw [h, hpad]
    change _ = clkMake (tagWord 2) (word (State.memPairs k) m) (word (State.memChoice k) b)
    rw [open_make (k := k) 2 (by decide), openCode, word_prod]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  · have h := clock_tagged (k := k) 3 (m, b)
    change _ = tagWord 3 ++ word (chosenCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (chosenCode k).width) false at h
    change word (clockCode k) (.corrected m b) = _ at h
    rw [h, maxWidth_clock, chosenCode_width,
      show pW k + 1 + (cW k + 1) - (pW k + 1 + cW k) = 1 by omega, chosenCode, word_prod]
    change _ = clkMake (tagWord 3) (word (State.memPairs k) m)
      (word (option (choice (batch k))) (some b))
    rw [clkMake, fixedTag_tag, chosenTag_tag, some_word]
    simp only [List.append_assoc]
    rfl
  · have h := clock_tagged (k := k) 4 (m, b)
    change _ = tagWord 4 ++ word (fixedCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (fixedCode k).width) false at h
    change word (clockCode k) (.sent m b) = _ at h
    rw [h, maxWidth_clock, fixedCode_width,
      show pW k + 1 + (cW k + 1) - (pW k + cW k) = 2 by omega, fixedCode, word_prod]
    change _ = clkMake (tagWord 4) (word (option (pairs (batch k) (fields k))) (some m))
      (word (option (choice (batch k))) (some b))
    rw [clkMake, fixedTag_tag, some_word, some_word]
    simp only [List.append_assoc]
    rfl
  · have h := clock_tagged (k := k) 5 (m, b)
    change _ = tagWord 5 ++ word (fixedCode k) (m, b) ++
      List.replicate (maxWidth clockFields k - (fixedCode k).width) false at h
    change word (clockCode k) (.done m b) = _ at h
    rw [h, maxWidth_clock, fixedCode_width,
      show pW k + 1 + (cW k + 1) - (pW k + cW k) = 2 by omega, fixedCode, word_prod]
    change _ = clkMake (tagWord 5) (word (option (pairs (batch k) (fields k))) (some m))
      (word (option (choice (batch k))) (some b))
    rw [clkMake, fixedTag_tag, some_word, some_word]
    simp only [List.append_assoc]
    rfl

/-! ### Readers -/

/-- The tag word of a clock word. -/
def clkTagW (w : List Bool) : List Bool := w.take 3

/-- The option word of the pairs of a clock word. -/
def clkMW (k : ℕ) (w : List Bool) : List Bool :=
  if fixedTag (clkTagW w) then true :: slice w 3 (pW k) else slice w 3 (pW k + 1)

/-- The option word of the choice of a clock word. -/
def clkBW (k : ℕ) (w : List Bool) : List Bool :=
  if fixedTag (clkTagW w) then true :: slice w (3 + pW k) (cW k)
  else if chosenTag (clkTagW w) then true :: slice w (4 + pW k) (cW k)
  else slice w (4 + pW k) (cW k + 1)

theorem slice_mid (t u r : List Bool) (n : ℕ) (ht : t.length = n) :
    slice (t ++ (u ++ r)) n u.length = u := by
  subst ht
  simp only [slice, List.drop_left, List.take_left]

theorem slice_third (t u v r : List Bool) (n : ℕ) (ht : t.length + u.length = n) :
    slice (t ++ (u ++ (v ++ r))) n v.length = v := by
  subst ht
  rw [← List.append_assoc t]
  simp only [slice, List.drop_left', List.length_append, List.take_left]

section Make
variable {k : ℕ} {t : List Bool} (ht : t.length = 3)
include ht

theorem clkTagW_make (mo bo : List Bool) : clkTagW (clkMake t mo bo) = t := by
  unfold clkTagW clkMake
  split_ifs <;> exact List.take_left' ht

theorem clkMW_fixed (hf : fixedTag t = true) (m bo : List Bool) (hm : m.length = pW k) :
    clkMW k (clkMake t (true :: m) bo) = true :: m := by
  rw [clkMW, clkTagW_make ht, if_pos hf, clkMake, if_pos hf, ← hm]
  exact congrArg _ (slice_mid t m _ 3 ht)

theorem clkMW_open (hf : fixedTag t = false) (mo bo : List Bool) (hm : mo.length = pW k + 1) :
    clkMW k (clkMake t mo bo) = mo := by
  rw [clkMW, clkTagW_make ht, hf, clkMake, hf, ← hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact slice_mid t mo _ 3 ht
  · exact slice_mid t mo _ 3 ht

theorem clkBW_fixed (hf : fixedTag t = true) (m b : List Bool) (hm : m.length = pW k)
    (hb : b.length = cW k) : clkBW k (clkMake t (true :: m) (true :: b)) = true :: b := by
  rw [clkBW, clkTagW_make ht, if_pos hf, clkMake, if_pos hf, ← hb]
  exact congrArg _ (slice_third t m b _ _ (by omega))

theorem clkBW_chosen (hf : fixedTag t = false) (hc : chosenTag t = true) (mo b : List Bool)
    (hm : mo.length = pW k + 1) (hb : b.length = cW k) :
    clkBW k (clkMake t mo (true :: b)) = true :: b := by
  rw [clkBW, clkTagW_make ht, hf, hc, clkMake, hf, hc, ← hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact congrArg _ (slice_third t mo b _ _ (by omega))

theorem clkBW_open (hf : fixedTag t = false) (hc : chosenTag t = false) (mo bo : List Bool)
    (hm : mo.length = pW k + 1) (hb : bo.length = cW k + 1) :
    clkBW k (clkMake t mo bo) = bo := by
  rw [clkBW, clkTagW_make ht, hf, hc, clkMake, hf, hc, ← hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := slice_third t mo bo [] (4 + pW k) (by omega)
  rwa [List.append_nil] at h

end Make

theorem length_memPairs {k : ℕ} (m : Option (batch k).Pairs) :
    (word (State.memPairs k) m).length = pW k + 1 := by
  rw [length_word, memPairs_width]

theorem length_memChoice {k : ℕ} (b : Option (batch k).Choice) :
    (word (State.memChoice k) b).length = cW k + 1 := by
  rw [length_word, memChoice_width]

theorem length_pairs {k : ℕ} (m : (batch k).Pairs) :
    (word (pairs (batch k) (fields k)) m).length = pW k := length_word _ _

theorem length_choice {k : ℕ} (b : (batch k).Choice) :
    (word (choice (batch k)) b).length = cW k := length_word _ _

theorem clkTagW_word {k : ℕ} (x : Clock (batch k)) :
    clkTagW (word (clockCode k) x) = tagWord (ctag x) := by
  rw [clock_word]; exact clkTagW_make (tagWord_length6 _) _ _

private theorem nf (i : Fin 6) (h : (decide (i = 4) || decide (i = 5)) = false) :
    fixedTag (tagWord i) = false := by rw [fixedTag_tag]; exact h

private theorem nc (i : Fin 6) (h : decide (i = 3) = false) : chosenTag (tagWord i) = false := by
  rw [chosenTag_tag]; exact h

theorem clkMW_word {k : ℕ} (x : Clock (batch k)) :
    clkMW k (word (clockCode k) x) = word (State.memPairs k) (cM x) := by
  rw [clock_word]
  rcases x with ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩
  · exact clkMW_open (tagWord_length6 0) (nf 0 rfl) _ _ (length_memPairs _)
  · exact clkMW_open (tagWord_length6 1) (nf 1 rfl) _ _ (length_memPairs _)
  · exact clkMW_open (tagWord_length6 2) (nf 2 rfl) _ _ (length_memPairs _)
  · exact clkMW_open (tagWord_length6 3) (nf 3 rfl) _ _ (length_memPairs _)
  · change clkMW k (clkMake (tagWord 4) (word (option (pairs (batch k) (fields k))) (some m))
      (word (State.memChoice k) (some b))) = word (option (pairs (batch k) (fields k))) (some m)
    rw [some_word]
    exact clkMW_fixed (tagWord_length6 4) (by rw [fixedTag_tag]; rfl) _ _ (length_pairs _)
  · change clkMW k (clkMake (tagWord 5) (word (option (pairs (batch k) (fields k))) (some m))
      (word (State.memChoice k) (some b))) = word (option (pairs (batch k) (fields k))) (some m)
    rw [some_word]
    exact clkMW_fixed (tagWord_length6 5) (by rw [fixedTag_tag]; rfl) _ _ (length_pairs _)

theorem clkBW_word {k : ℕ} (x : Clock (batch k)) :
    clkBW k (word (clockCode k) x) = word (State.memChoice k) (cB x) := by
  rw [clock_word]
  rcases x with ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩
  · exact clkBW_open (tagWord_length6 0) (nf 0 rfl) (nc 0 rfl) _ _ (length_memPairs _)
      (length_memChoice _)
  · exact clkBW_open (tagWord_length6 1) (nf 1 rfl) (nc 1 rfl) _ _ (length_memPairs _)
      (length_memChoice _)
  · exact clkBW_open (tagWord_length6 2) (nf 2 rfl) (nc 2 rfl) _ _ (length_memPairs _)
      (length_memChoice _)
  · change clkBW k (clkMake (tagWord 3) (word (State.memPairs k) m)
      (word (option (choice (batch k))) (some b))) = word (option (choice (batch k))) (some b)
    rw [some_word]
    exact clkBW_chosen (tagWord_length6 3) (nf 3 rfl) (by rw [chosenTag_tag]; rfl) _ _
      (length_memPairs _) (length_choice _)
  · change clkBW k (clkMake (tagWord 4) (word (option (pairs (batch k) (fields k))) (some m))
      (word (option (choice (batch k))) (some b))) = word (option (choice (batch k))) (some b)
    rw [some_word, some_word]
    exact clkBW_fixed (tagWord_length6 4) (by rw [fixedTag_tag]; rfl) _ _ (length_pairs _)
      (length_choice _)
  · change clkBW k (clkMake (tagWord 5) (word (option (pairs (batch k) (fields k))) (some m))
      (word (option (choice (batch k))) (some b))) = word (option (choice (batch k))) (some b)
    rw [some_word, some_word]
    exact clkBW_fixed (tagWord_length6 5) (by rw [fixedTag_tag]; rfl) _ _ (length_pairs _)
      (length_choice _)

/-! ### Polynomial time -/

section Lift
variable {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} (hk : ComputableInPolyTime κ enc encUnary)

theorem fixedTag_ppt {t : X → List Bool} (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun x => fixedTag (t x)) enc encBool :=
  (decide_eq' ht (const _)).bool_or' (decide_eq' ht (const _))

theorem chosenTag_ppt {t : X → List Bool} (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun x => chosenTag (t x)) enc encBool :=
  decide_eq' ht (const _)

theorem clkMake_ppt {t mo bo : X → List Bool} (ht : ComputableInPolyTime t enc encBits)
    (hm : ComputableInPolyTime mo enc encBits) (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => clkMake (t x) (mo x) (bo x)) enc encBits := by
  have hm1 := bitsDropWithInput hm (const 1)
  have hb1 := bitsDropWithInput hb (const 1)
  exact (fixedTag_ppt ht).ite (bitsAppend ht (bitsAppend hm1 (bitsAppend hb1 (const _))))
    ((chosenTag_ppt ht).ite (bitsAppend ht (bitsAppend hm (bitsAppend hb1 (const _))))
      (bitsAppend ht (bitsAppend hm hb)))

theorem clkTagW_ppt {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => clkTagW (w x)) enc encBits :=
  bitsTakeWithInput hw (const 3)

include hk

theorem clkMW_ppt {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => clkMW (κ x) (w x)) enc encBits := by
  have hp := pW_ppt.comp hk
  exact (fixedTag_ppt (clkTagW_ppt hw)).ite
    (bitsCons (const true) (HonestQPTFrame.slice_lift hw (const 3) hp))
    (HonestQPTFrame.slice_lift hw (const 3) (unary_add' hp (const 1)))

theorem clkBW_ppt {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => clkBW (κ x) (w x)) enc encBits := by
  have hp := pW_ppt.comp hk
  have hc := cW_ppt.comp hk
  exact (fixedTag_ppt (clkTagW_ppt hw)).ite
    (bitsCons (const true) (HonestQPTFrame.slice_lift hw (unary_add' (const 3) hp) hc))
    ((chosenTag_ppt (clkTagW_ppt hw)).ite
      (bitsCons (const true) (HonestQPTFrame.slice_lift hw (unary_add' (const 4) hp) hc))
      (HonestQPTFrame.slice_lift hw (unary_add' (const 4) hp) (unary_add' hc (const 1))))

end Lift

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
