import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Decrypt
import QromOT.Grouped.Certified.Compile.Kernel.Linear
import QromOT.Grouped.Inspect

/-! # X1s2: the extraction `extract c anchor S.cands` on words

The labels table `c : G → A → I → L` is carried in `cubeCode k`: group by group, the four
branches in base-two order (`Wire.branches`), two labels each. The anchor `r.choice` is read from
the receiver tape word (`CheckAux.choiceAt`).

* `labAt k cw g t j`: the label of group `g`, branch position `t`, bit position `j`;
* `candAt`: the candidate `c g (anchor g) j + c g a j` (`candAt_exact`);
* `alignedAt`, `countAt`, `scoreAt`: `Aligned`, the local set sizes and the score
  (`scoreAt_exact`), the score in binary;
* `candList`: the candidates in the order of `(shape k).cands` (group, then branch, then
  position; `candList_exact`);
* `extractW`: the first maximiser (`List.argmax`, `extractW_exact`), a fold over the candidate
  list (`argmax_getD_eq_foldl`), polynomial time (`extractW_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branchIndex_ppt
  branchIndex_digit bits_width')
open FourWay.LinearWord (addWord addWord_ppt addWord_exact length_addWord_le)
open CheckAux (choiceAt choiceAt_exact)

/-! ### Generic list facts -/

theorem word_inj {X : Type} (c : BitCode X) {x y : X} (h : word c x = word c y) : x = y :=
  c.enc.injective (List.ofFn_injective h)

/-- A count over `List.range m` is a sum over `Fin m`. -/
theorem countP_range (m : ℕ) (q : ℕ → Bool) :
    (List.range m).countP q = ∑ t : Fin m, if q t then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.countP_singleton]

/-- A product over `List.range m` is a product over `Fin m`. -/
theorem prod_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).prod = ∏ t : Fin m, f t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

section Argmax
variable {α β : Type} (f : α → ℕ)

/-- The step of the first-maximiser fold. -/
def bestStep (b x : α) : α := if f b < f x then x else b

theorem foldl_argAux (xs : List α) (c : α) :
    xs.foldl (List.argAux fun b c => f c < f b) (some c) = some (xs.foldl (bestStep f) c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.argAux, bestStep]
    split_ifs with h <;> exact ih _

/-- **`argmax` as a fold** from the head of the list. -/
theorem argmax_getD_eq_foldl (l : List α) (z : α) :
    (l.argmax f).getD z = l.tail.foldl (bestStep f) (l.headD z) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    rw [List.argmax, List.foldl_cons]
    change (xs.foldl _ (some x)).getD z = _
    rw [foldl_argAux]
    rfl

/-- `argmax` commutes with a map that preserves the scores. -/
theorem argmax_map (f' : β → ℕ) (w : α → β) (l : List α) (h : ∀ x ∈ l, f' (w x) = f x) :
    (l.map w).argmax f' = (l.argmax f).map w := by
  unfold List.argmax
  suffices H : ∀ (o : Option α), (∀ c ∈ o, f' (w c) = f c) →
      (l.map w).foldl (List.argAux fun b c => f' c < f' b) (o.map w) =
        (l.foldl (List.argAux fun b c => f c < f b) o).map w from H none (by simp)
  induction l with
  | nil => intro o _; rfl
  | cons x xs ih =>
    intro o ho
    have hx := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, f' (w y) = f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.foldl_cons]
    cases o with
    | none =>
      exact ih hxs (some x) (by simpa using hx)
    | some c =>
      have hc := ho c rfl
      simp only [Option.map_some, List.argAux, hx, hc]
      split_ifs with hb
      · exact ih hxs (some x) (by simpa using hx)
      · exact ih hxs (some c) (by simpa using hc)

end Argmax

/-! ### The labels table -/

/-- **The code of the labels table**: group by group, the four branches in base-two order, two
labels each. -/
abbrev cubeCode (k : ℕ) : BitCode ((shape k).G → (shape k).A → (shape k).I → (batch k).L) :=
  (Wire.branches ((batch k).labCode.pi 2)).pi (n k)

/-- The label of group `g`, branch position `t`, bit position `j`. -/
def labAt (k : ℕ) (cw : List Bool) (g t j : ℕ) : List Bool :=
  blockWord (batch k).labCode.width j
    (blockWord ((batch k).labCode.pi 2).width t
      (blockWord (Wire.branches ((batch k).labCode.pi 2)).width g cw))

theorem labAt_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (g : Fin (n k)) (a : Layout.Digit) (j : Fin 2) :
    labAt k (word (cubeCode k) c) g (Wire.branchEquiv a) j = word (batch k).labCode (c g a j) := by
  unfold labAt
  have h1 : blockWord (Wire.branches ((batch k).labCode.pi 2)).width g (word (cubeCode k) c) =
      word (Wire.branches ((batch k).labCode.pi 2)) (c g) := block_pi _ c g
  have h2 : blockWord ((batch k).labCode.pi 2).width (Wire.branchEquiv a)
      (word (Wire.branches ((batch k).labCode.pi 2)) (c g)) = word ((batch k).labCode.pi 2) (c g a) := by
    have h := block_pi ((batch k).labCode.pi 2) (fun t => c g (Wire.branchEquiv.symm t))
      (Wire.branchEquiv a)
    rw [Equiv.symm_apply_apply] at h
    exact h
  rw [h1, h2]
  exact block_pi _ (c g a) j

/-- The anchor branch position of group `g`, from the receiver tape word. -/
def anchorAt (rw : List Bool) (g : ℕ) : ℕ := branchIndex (choiceAt rw g)

theorem anchorAt_exact (k : ℕ) (r : (shape k).Receiver) (g : Fin (n k)) :
    anchorAt (word (State.receiver k) r) g = Wire.branchEquiv (r.choice g) := by
  rw [anchorAt, choiceAt_exact, branchIndex_digit]

/-- The candidate `c g (anchor g) j + c g a j` at branch position `t`. -/
def candAt (k : ℕ) (cw rw : List Bool) (g t j : ℕ) : List Bool :=
  addWord (labAt k cw g (anchorAt rw g) j) (labAt k cw g t j)

theorem candAt_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) (g : Fin (n k)) (a : Layout.Digit) (j : Fin 2) :
    candAt k (word (cubeCode k) c) (word (State.receiver k) r) g (Wire.branchEquiv a) j =
      word (batch k).labCode (c g (r.choice g) j + c g a j) := by
  rw [candAt, anchorAt_exact, labAt_exact, labAt_exact]
  exact addWord_exact _ _

/-- The word of the zero label. -/
def zeroW (k : ℕ) : List Bool := List.replicate (label k) false

theorem zeroW_exact (k : ℕ) : word (batch k).labCode 0 = zeroW k := by
  change word (bitsCode (label k)) 0 = _
  rw [LayoutKernel.word_bits]
  exact List.eq_replicate_iff.mpr ⟨List.length_ofFn, fun b hb => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    rfl⟩

/-! ### Scores -/

/-- `Aligned δ (c g anchor) (c g a)` at branch position `t`. -/
def alignedAt (k : ℕ) (cw rw : List Bool) (g t : ℕ) (δw : List Bool) : Bool :=
  (List.range 2).all fun j => decide (candAt k cw rw g t j = zeroW k) || decide (candAt k cw rw g t j = δw)

theorem alignedAt_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) (g : Fin (n k)) (a : Layout.Digit) (δ : (batch k).L) :
    alignedAt k (word (cubeCode k) c) (word (State.receiver k) r) g (Wire.branchEquiv a)
        (word (batch k).labCode δ) = true ↔ Aligned δ (c g (r.choice g)) (c g a) := by
  rw [alignedAt, List.all_eq_true]
  constructor
  · intro h j
    have hj := h (Fin.val (n := 2) j) (List.mem_range.mpr j.isLt)
    rw [candAt_exact, ← zeroW_exact, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hj
    exact hj.imp (word_inj _) (word_inj _)
  · intro h j hj
    have e := candAt_exact k c r g a ⟨j, List.mem_range.mp hj⟩
    simp only at e
    rw [e, ← zeroW_exact, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    exact (h ⟨j, List.mem_range.mp hj⟩).imp (congrArg _) (congrArg _)

/-- The size of the local set of group `g`. -/
def countAt (k : ℕ) (cw rw : List Bool) (g : ℕ) (δw : List Bool) : ℕ :=
  (List.range 4).countP fun t => alignedAt k cw rw g t δw

open scoped Classical in
theorem countAt_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) (g : Fin (n k)) (δ : (batch k).L) :
    countAt k (word (cubeCode k) c) (word (State.receiver k) r) g (word (batch k).labCode δ) =
      (localSet (c g) (r.choice g) δ).card := by
  rw [countAt, countP_range, localSet, Finset.card_filter]
  refine Eq.trans ?_ (Equiv.sum_comp Wire.branchEquiv.symm _)
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := alignedAt_exact k c r g (Wire.branchEquiv.symm t) δ
  rw [Equiv.apply_symm_apply] at e
  by_cases hA : Aligned δ (c g (r.choice g)) (c g (Wire.branchEquiv.symm t))
  · rw [if_pos (e.mpr hA), if_pos hA]
  · rw [if_neg (mt e.mp hA), if_neg hA]

/-- **The score** of a candidate word, in binary. -/
def scoreAt (k : ℕ) (cw rw : List Bool) (δw : List Bool) : ℕ :=
  ((List.range (n k)).map fun g => countAt k cw rw g δw).prod

theorem scoreAt_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) (δ : (batch k).L) :
    scoreAt k (word (cubeCode k) c) (word (State.receiver k) r) (word (batch k).labCode δ) =
      score c r.choice δ := by
  rw [scoreAt, prod_range, score]
  exact Finset.prod_congr rfl fun g _ => countAt_exact k c r g δ

/-! ### The candidates -/

/-- The candidates in the order of `(shape k).cands`: position `q` is group `q / 8`, branch
position `q % 8 / 2`, bit position `q % 2`. -/
def candList (k : ℕ) (cw rw : List Bool) : List (List Bool) :=
  (List.range (n k * 8)).map fun q => candAt k cw rw (q / 8) (q % 8 / 2) (q % 2)

theorem card_cands (k : ℕ) :
    Fintype.card (shape k).G * (Fintype.card (shape k).A * Fintype.card (shape k).I) = n k * 8 := by
  change Fintype.card (Fin (n k)) * (Fintype.card (Fin 2 → ZMod 2) * Fintype.card (Fin 2)) = _
  simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
  norm_num

theorem branch_digitEnum_symm (s : Fin (Fintype.card Layout.Digit)) :
    (Wire.branchEquiv (Grouped.digitEnum.symm s) : ℕ) = s := by
  unfold Grouped.digitEnum Wire.branchEquiv
  rw [Equiv.symm_trans_apply]
  exact (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)).trans (by simp; rfl)

theorem cands_symm (k : ℕ) (t : Fin (Fintype.card (shape k).G *
    (Fintype.card (shape k).A * Fintype.card (shape k).I))) :
    Fin.val (n := n k) ((shape k).cands.symm t).1 = t.val / 8 ∧
      (Wire.branchEquiv ((shape k).cands.symm t).2.1 : ℕ) = t.val % 8 / 2 ∧
      Fin.val (n := 2) ((shape k).cands.symm t).2.2 = t.val % 2 := by
  have hA : Fintype.card (shape k).A * Fintype.card (shape k).I = 8 := by
    change Fintype.card (Fin 2 → ZMod 2) * Fintype.card (Fin 2) = 8
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
    norm_num
  have hI : Fintype.card (shape k).I = 2 := Fintype.card_fin 2
  refine ⟨?_, ?_, ?_⟩
  · change ((finProdFinEquiv.symm t).1 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    exact congrArg _ hA
  · change (Wire.branchEquiv (Grouped.digitEnum.symm
      (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1) : ℕ) = _
    rw [branch_digitEnum_symm, finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply,
      Fin.coe_divNat, Fin.coe_modNat]
    have hD : Fintype.card Layout.Digit = 4 := by simp
    generalize t.val = q
    simp only [hD, hI]
  · change ((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply, Fin.coe_modNat, Fin.coe_modNat,
      Nat.mod_mul_left_mod]
    exact congrArg _ hI

theorem candList_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) :
    candList k (word (cubeCode k) c) (word (State.receiver k) r) =
      (candidateList c r.choice (shape k).cands).map (word (batch k).labCode) := by
  apply List.ext_getElem
  · simp only [candList, candidateList, List.length_map, List.length_range, List.length_ofFn,
      card_cands]
  · intro q h1 h2
    simp only [candList, candidateList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    obtain ⟨hg, ha, hj⟩ := cands_symm k ⟨q, by simpa [candidateList] using h2⟩
    dsimp only at hg ha hj
    rw [← hg, ← ha, ← hj]
    exact candAt_exact k c r _ _ _

/-- **The extraction on words**: the first maximiser of the score, zero on the empty list. -/
def extractW (k : ℕ) (cw rw : List Bool) : List Bool :=
  ((candList k cw rw).argmax (scoreAt k cw rw)).getD (zeroW k)

theorem extractW_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) :
    extractW k (word (cubeCode k) c) (word (State.receiver k) r) =
      word (batch k).labCode (extract c r.choice (shape k).cands) := by
  rw [extractW, candList_exact, argmax_map (score c r.choice) _ _ _
    (fun δ _ => scoreAt_exact k c r δ), extract, ← zeroW_exact, Option.getD_map]

end QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
