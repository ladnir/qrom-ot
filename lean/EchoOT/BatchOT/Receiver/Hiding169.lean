module

public import EchoOT.BatchOTq.Receiver.Rows.Worlds
public import EchoOT.BatchOT.Instance
public import EchoOT.BatchOT.RowCipher

/-!
# Tail hiding of the row cipher of `batch169`

*Vendored excerpt* of `lean/EchoOT/BatchOT/Receiver/Hiding169.lean` (whole file; see
`output/final/vendored-f2.md`). The import of `Receiver.Steps` (old model) is replaced by
`EchoOT.BatchOTq.Receiver.Rows.Worlds`, whose `RowHiding` is the unchanged copy of the old
structure, opened below so that the text is unchanged. Everything else is unchanged.

`rowHiding169 : RowHiding batch169` instantiates the interface of the row switch with the real
row cipher `Instance.encrypt` (`RowCipher.rowCt`).

* `Tail = ℤ₈²⁸¹`; `replaceTail h ct v` replaces the tail of branch `h`.
* `dist A DU k D h` is `SecondMoment.tvC` of the retained part `RowCipher.retained` (head and
  sibling tail, sibling key `k (h + 1)`, offset `D (h + 1)`) and the target tail
  `RowCipher.tailF` (target key and offset `(k h, D h)`), both at the zero label. This is the
  variation distance between the law of `((U, V_{h+1}), V_h)` and the law of
  `((U, V_{h+1}), uniform)` with the encryption coins averaged.
* `dist_eq_tvC`: `dist` equals the same `tvC` at **any** labels (`tvC_label`: the labels shift
  both tails by fixed vectors, a bijection of the outcome space); `dist_zero`, `dist_one` are the
  quantities of `RowCipher.tail_hiding_zero` and `RowCipher.tail_hiding_one`.
* `test_le`: a label `μ` shifts the two tails by the fixed vectors `4 C(μ_a) - 4 C(0)`
  (`encrypt_eq_shift`); composing the test with this shift (a bijection, and a translation of
  the replaced tail) reduces to the zero label, where both sides are integrals against
  `realC` and `idealC` (`expect_encrypt`, `expect_replace`) and `abs_sum_sub_le` is the usual
  bound by the variation distance.
* `mean_sq` is `SecondMoment.mean_sq_tv_coins` with `RowCipher.tail_pairC`, and
  `τ = ½ √(360¹⁰²⁴ 8⁵⁶² / 133¹⁵³⁶)`; `tau169_le` bounds it by `2⁻²²⁸`.
-/

@[expose] public noncomputable section

namespace EchoOT.BatchOT.Receiver.Hiding169

open Finset Cslib
open Fintype (card)
open scoped BigOperators
open EchoOT.BatchOT.Ring512 (q R)
open EchoOT.BatchOT.SecondMoment (realC idealC tvC)
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

/-! ### Integrals against the real and the ideal law -/

section Generic

variable {Y Cu Cv K U V : Type*} [Fintype Y] [Fintype Cu] [Fintype Cv] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

/-- Integrating against the real law is averaging over the tape and both coin vectors. -/
theorem sum_realC_mul (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K) (F : U × V → ℝ) :
    ∑ p, realC g f k p * F p = 𝔼 x : Y × Cu × Cv, F (g x.1 x.2.1, f k x.1 x.2.2) := by
  have inner : ∀ x : Y × Cu × Cv,
      ∑ p : U × V, (if g x.1 x.2.1 = p.1 ∧ f k x.1 x.2.2 = p.2 then (1 : ℝ) else 0) * F p =
        F (g x.1 x.2.1, f k x.1 x.2.2) := by
    intro x
    have e : ∀ p : U × V, (g x.1 x.2.1 = p.1 ∧ f k x.1 x.2.2 = p.2) ↔
        (g x.1 x.2.1, f k x.1 x.2.2) = p := fun p => by
      rw [Prod.ext_iff]
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  simp only [realC, natCast_card_filter, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [inner]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_assoc]

omit [DecidableEq V] in
/-- Integrating against the ideal law: the target replaced by an independent uniform value. -/
theorem sum_idealC_mul (g : Y → Cu → U) (F : U × V → ℝ) :
    ∑ p, idealC g p * F p = 𝔼 a : Y × Cu, 𝔼 v : V, F (g a.1 a.2, v) := by
  have inner : ∀ a : Y × Cu, ∑ p : U × V, (if g a.1 a.2 = p.1 then (1 : ℝ) else 0) * F p =
      ∑ v : V, F (g a.1 a.2, v) := by
    intro a
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
  simp only [idealC, natCast_card_filter, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [inner]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_prod, Nat.cast_mul]
  ring

theorem sum_realC [Nonempty Y] [Nonempty Cu] [Nonempty Cv] (g : Y → Cu → U)
    (f : K → Y → Cv → V) (k : K) : ∑ p, realC g f k p = 1 := by
  have h := sum_realC_mul g f k (fun _ => 1)
  simp only [mul_one, Fintype.expect_const] at h
  exact h

omit [DecidableEq V] in
theorem sum_idealC [Nonempty Y] [Nonempty Cu] [Nonempty V] (g : Y → Cu → U) :
    ∑ p : U × V, idealC g p = 1 := by
  have h := sum_idealC_mul (V := V) g (fun _ => 1)
  simp only [mul_one, Fintype.expect_const] at h
  exact h

omit [Fintype U] [Fintype V] in
theorem realC_nonneg (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K) (p : U × V) :
    0 ≤ realC g f k p := by
  unfold realC; positivity

omit [Fintype U] [DecidableEq V] in
theorem idealC_nonneg (g : Y → Cu → U) (p : U × V) : 0 ≤ idealC g p := by
  unfold idealC; positivity

theorem tvC_nonneg (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K) : 0 ≤ tvC g f k := by
  unfold tvC; positivity

theorem tvC_le_one [Nonempty Y] [Nonempty Cu] [Nonempty Cv] [Nonempty V] (g : Y → Cu → U)
    (f : K → Y → Cv → V) (k : K) : tvC g f k ≤ 1 := by
  have h : ∑ p, |realC g f k p - idealC g p| ≤ ∑ p, (realC g f k p + idealC g p) :=
    sum_le_sum fun p _ => by
      rw [abs_le]
      have := realC_nonneg g f k p
      have := idealC_nonneg g (V := V) p
      constructor <;> linarith
  rw [sum_add_distrib, sum_realC, sum_idealC] at h
  unfold tvC
  linarith

end Generic

/-- A `[0, 1]`-valued test separates two laws of equal mass by at most half their `ℓ¹`
distance. -/
theorem abs_sum_sub_le {ι : Type*} [Fintype ι] (r i F : ι → ℝ) (hri : ∑ x, r x = ∑ x, i x)
    (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1) :
    |∑ x, r x * F x - ∑ x, i x * F x| ≤ (1 / 2) * ∑ x, |r x - i x| := by
  have e : ∑ x, r x * F x - ∑ x, i x * F x = ∑ x, (r x - i x) * (F x - 1 / 2) := by
    have : ∑ x, (r x - i x) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, sum_sub_distrib, hri, sub_self, zero_mul]
    have key : ∑ x, (r x - i x) * (F x - 1 / 2) =
        (∑ x, r x * F x - ∑ x, i x * F x) - ∑ x, (r x - i x) * (1 / 2 : ℝ) := by
      simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [key, this, sub_zero]
  rw [e, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, mul_comm]
  have : |F x - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [h0 x, h1 x]
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-! ### The row cipher of `batch169` -/

open EchoOT.BatchOT.Instance (RowCt EncCoins encrypt batch169)
open EchoOT.BatchOT.RowCipher (Tape Cu Cv Ret retained tailF tailCt head)

/-- One tail, `ℤ₈²⁸¹`. -/
abbrev Tail := Fin 281 → ZMod 8

/-- Replace the tail of branch `h` by `v`. -/
def replaceTail (h : ZMod 2) (ct : RowCt) (v : Tail) : RowCt :=
  if h = 0 then (ct.1, v, ct.2.2) else (ct.1, ct.2.1, v)

/-- Reassemble a row ciphertext from the retained part (head, sibling tail) and the target tail
of branch `h`. -/
def assemble (h : ZMod 2) (p : Ret × Tail) : RowCt :=
  if h = 0 then (p.1.1, p.2, p.1.2) else (p.1.1, p.1.2, p.2)

/-- The variation distance at keys `k` and offsets `D` of target branch `h`, at the zero
label: `tvC` of the retained part with sibling key `k (h + 1)` and offset `D (h + 1)` and the
target tail with key and offset `(k h, D h)`. -/
def dist (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) : ℝ :=
  tvC (retained A DU (k (h + 1)) (D (h + 1)) 0) (tailF 0) (k h, D h)

theorem zmod2_add_one_ne (h : ZMod 2) : h + 1 ≠ h := by
  revert h; decide

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- Split the encryption coins into tape, retained coins and target coins for target `0`. -/
def split0 : EncCoins ≃ Tape × Cu × Cv where
  toFun c := (c.1, (c.2.1, c.2.2.2), c.2.2.1)
  invFun x := (x.1, x.2.1.1, x.2.2, x.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split the encryption coins into tape, retained coins and target coins for target `1`. -/
def split1 : EncCoins ≃ Tape × Cu × Cv where
  toFun c := (c.1, (c.2.1, c.2.2.1), c.2.2.2)
  invFun x := (x.1, x.2.1.1, x.2.1.2, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The split coins of target branch `h`. -/
def split (h : ZMod 2) : EncCoins ≃ Tape × Cu × Cv := if h = 0 then split0 else split1

theorem encrypt_split (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) (c : EncCoins) :
    encrypt A DU k μ D c = assemble h
      (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1)) (split h c).1 (split h c).2.1,
        tailF (μ h) (k h, D h) (split h c).1 (split h c).2.2) := by
  rcases zmod2_cases h with rfl | rfl
  · simp only [split, assemble, ite_true, zero_add]
    rfl
  · simp only [split, assemble, zmod2_one_ne_zero, ite_false, zmod2_one_add_one]
    rfl

theorem expect_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (G : α → ℝ) :
    𝔼 z : α × β, G z.1 = 𝔼 a, G a := by
  have := Finset.expect_product' (univ : Finset α) (univ : Finset β) (fun a _ => G a)
  simpa [Finset.univ_product_univ, Fintype.expect_const] using this

/-- The honest row integrates a test against the real law. -/
theorem expect_encrypt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ) :
    𝔼 c : EncCoins, f (encrypt A DU k μ D c) =
      ∑ p, realC (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))) (tailF (μ h)) (k h, D h) p *
        f (assemble h p) := by
  rw [sum_realC_mul]
  simp only [encrypt_split A DU k μ D h]
  exact Fintype.expect_equiv (split h) _ _ fun _ => rfl

/-- The replaced row integrates a test against the ideal law. -/
theorem expect_replace (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ) :
    𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v) =
      ∑ p, idealC (V := Tail) (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))) p *
        f (assemble h p) := by
  rw [sum_idealC_mul]
  set g := retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))
  have e : ∀ c : EncCoins, ∀ v, replaceTail h (encrypt A DU k μ D c) v =
      assemble h (g (split h c).1 (split h c).2.1, v) := by
    intro c v
    rcases zmod2_cases h with rfl | rfl
    · simp only [g, split, assemble, replaceTail, ite_true, zero_add]
      rfl
    · simp only [g, split, assemble, replaceTail, zmod2_one_ne_zero, ite_false, zmod2_one_add_one]
      rfl
  simp only [e]
  rw [Fintype.expect_equiv (split h) _ (fun x => 𝔼 v : Tail, f (assemble h (g x.1 x.2.1, v)))
    fun _ => rfl]
  rw [← expect_fst (β := Cv) (fun a : Tape × Cu => 𝔼 v : Tail, f (assemble h (g a.1 a.2, v)))]
  exact Fintype.expect_equiv (Equiv.prodAssoc Tape Cu Cv).symm _ _ fun _ => rfl

/-! ### Labels shift the tails -/

/-- The shift of a tail by label `μ` relative to the zero label. -/
def lshift (μ : Label) : Tail := 4 • RowCipher.code μ - 4 • RowCipher.code 0

/-- Shift both tails by the labels `μ`. -/
def shift (μ : ZMod 2 → Label) (ct : RowCt) : RowCt :=
  (ct.1, ct.2.1 + lshift (μ 0), ct.2.2 + lshift (μ 1))

theorem tailCt_label (P : Fin 3 → R) (D : Fin 281 → ZMod q) (μ : Label) (y : Tape)
    (J : Cv) : tailCt P D μ y J = tailCt P D 0 y J + lshift μ := by
  simp only [tailCt, lshift]
  abel

/-- The labels enter the row by a fixed shift of the two tails. -/
theorem encrypt_eq_shift (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R)
    (k : ZMod 2 → Fin 3 → R) (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q)
    (c : EncCoins) : encrypt A DU k μ D c = shift μ (encrypt A DU k 0 D c) := by
  simp only [encrypt, RowCipher.rowCt, shift, Pi.zero_apply]
  rw [tailCt_label _ _ (μ 0), tailCt_label _ _ (μ 1)]

theorem replaceTail_shift (μ : ZMod 2 → Label) (h : ZMod 2) (ct : RowCt) (v : Tail) :
    replaceTail h (shift μ ct) v = shift μ (replaceTail h ct (v - lshift (μ h))) := by
  rcases zmod2_cases h with rfl | rfl
  · simp only [replaceTail, shift, ite_true, sub_add_cancel]
  · simp only [replaceTail, shift, zmod2_one_ne_zero, ite_false, sub_add_cancel]

/-! ### `dist` at every label -/

/-- Shift the sibling tail of a retained part. -/
def retShift (s : Tail) : Ret ≃ Ret := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight s)

/-- Shift the sibling tail and the target tail. -/
def pairShift (s' s : Tail) : Ret × Tail ≃ Ret × Tail :=
  Equiv.prodCongr (retShift s') (Equiv.addRight s)

theorem retained_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P : Fin 3 → R)
    (D : Fin 281 → ZMod q) (μ : Label) (y : Tape) (c : Cu) :
    retained A DU P D μ y c = retShift (lshift μ) (retained A DU P D 0 y c) := by
  simp only [retained, retShift, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_addRight,
    Prod.map, id, tailCt_label _ _ μ]

theorem tailF_label (μ : Label) (k : RowCipher.Key) (y : Tape) (J : Cv) :
    tailF μ k y J = tailF 0 k y J + lshift μ :=
  tailCt_label _ _ μ y J

theorem realC_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P : Fin 3 → R)
    (D : Fin 281 → ZMod q) (μ' μ : Label) (k : RowCipher.Key) (p : Ret × Tail) :
    realC (retained A DU P D μ') (tailF μ) k (pairShift (lshift μ') (lshift μ) p) =
      realC (retained A DU P D 0) (tailF 0) k p := by
  unfold realC
  refine congrArg (fun s : Finset (Tape × Cu × Cv) =>
    (#s : ℝ) / ((card Tape : ℝ) * card Cu * card Cv)) (Finset.filter_congr fun x _ => ?_)
  have h1 : (pairShift (lshift μ') (lshift μ) p).1 = retShift (lshift μ') p.1 := rfl
  have h2 : (pairShift (lshift μ') (lshift μ) p).2 = p.2 + lshift μ := rfl
  rw [retained_label, h1, h2, Equiv.apply_eq_iff_eq, tailF_label, add_left_inj]

theorem idealC_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P : Fin 3 → R)
    (D : Fin 281 → ZMod q) (μ' μ : Label) (p : Ret × Tail) :
    idealC (V := Tail) (retained A DU P D μ') (pairShift (lshift μ') (lshift μ) p) =
      idealC (V := Tail) (retained A DU P D 0) p := by
  unfold idealC
  refine congrArg (fun s : Finset (Tape × Cu) =>
    (#s : ℝ) / ((card Tape : ℝ) * card Cu) / card Tail) (Finset.filter_congr fun x _ => ?_)
  rw [retained_label]
  exact (retShift (lshift μ')).apply_eq_iff_eq

/-- The variation distance does not depend on the labels: they shift both tails by fixed
vectors, a bijection of the outcome space that maps the real and the ideal law at the zero
label to those at the given labels. -/
theorem tvC_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P : Fin 3 → R)
    (D : Fin 281 → ZMod q) (μ' μ : Label) (k : RowCipher.Key) :
    tvC (retained A DU P D μ') (tailF μ) k = tvC (retained A DU P D 0) (tailF 0) k := by
  unfold tvC
  have e := Fintype.sum_equiv (pairShift (lshift μ') (lshift μ))
    (fun p => |realC (retained A DU P D 0) (tailF 0) k p -
      idealC (V := Tail) (retained A DU P D 0) p|)
    (fun p => |realC (retained A DU P D μ') (tailF μ) k p -
      idealC (V := Tail) (retained A DU P D μ') p|)
    (fun p => by simp only [realC_label, idealC_label])
  rw [e]

/-- `dist` is the variation distance of the target tail at **any** labels. -/
theorem dist_eq_tvC (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) :
    dist A DU k D h =
      tvC (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))) (tailF (μ h)) (k h, D h) :=
  (tvC_label _ _ _ _ _ _ _).symm

/-- Target branch `1`, sibling branch `0`: the quantity of `RowCipher.tail_hiding_one`. -/
theorem dist_one (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) :
    dist A DU k D 1 = tvC (retained A DU (k 0) (D 0) (μ 0)) (tailF (μ 1)) (k 1, D 1) := by
  rw [dist_eq_tvC A DU k μ D 1, zmod2_one_add_one]

/-- Target branch `0`, sibling branch `1`: the quantity of `RowCipher.tail_hiding_zero`. -/
theorem dist_zero (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) :
    dist A DU k D 0 = tvC (retained A DU (k 1) (D 1) (μ 1)) (tailF (μ 0)) (k 0, D 0) := by
  rw [dist_eq_tvC A DU k μ D 0, zero_add]

/-! ### The test bound -/

/-- **Test bound.** At every label, a `[0, 1]`-valued test separates the honest row from the row
with the tail of branch `h` replaced by a uniform tail by at most `dist`. -/
theorem test_le (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ)
    (h0 : ∀ c, 0 ≤ f c) (h1 : ∀ c, f c ≤ 1) :
    |𝔼 c : EncCoins, f (encrypt A DU k μ D c) -
      𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v)| ≤
      dist A DU k D h := by
  set f' : RowCt → ℝ := fun ct => f (shift μ ct)
  have e1 : ∀ c, f (encrypt A DU k μ D c) = f' (encrypt A DU k 0 D c) := fun c => by
    simp only [f', encrypt_eq_shift A DU k μ D c]
  have e2 : ∀ c, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v) =
      𝔼 v : Tail, f' (replaceTail h (encrypt A DU k 0 D c) v) := fun c => by
    simp only [f', encrypt_eq_shift A DU k μ D c, replaceTail_shift]
    exact Fintype.expect_equiv (Equiv.subRight (lshift (μ h))) _ _ fun _ => rfl
  simp only [e1, e2]
  rw [expect_encrypt A DU k 0 D h, expect_replace A DU k 0 D h]
  exact abs_sum_sub_le _ _ _ (by rw [sum_realC, sum_idealC]) (fun _ => h0 _) (fun _ => h1 _)

/-- The replaced row does not depend on the label of the replaced branch. -/
theorem replace_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ μ' : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) (e : EncCoins)
    (v : Tail) (hμ : μ (h + 1) = μ' (h + 1)) :
    replaceTail h (encrypt A DU k μ D e) v = replaceTail h (encrypt A DU k μ' D e) v := by
  rcases zmod2_cases h with rfl | rfl
  · rw [zero_add] at hμ
    simp only [replaceTail, ite_true, encrypt, RowCipher.rowCt, hμ]
  · rw [zmod2_one_add_one] at hμ
    simp only [replaceTail, zmod2_one_ne_zero, ite_false, encrypt, RowCipher.rowCt, hμ]

/-! ### Mean-square hiding -/

/-- The hiding bound `½ √(360¹⁰²⁴ 8⁵⁶² / 133¹⁵³⁶)`. -/
def τ : ℝ := (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536)

theorem τ_nonneg : 0 ≤ τ := by unfold τ; positivity

/-- **Mean-square hiding.** For a uniform target key and offset and any setup values, sibling
key and sibling offset, the mean squared distance is at most `τ²`. -/
theorem mean_sq (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (h : ZMod 2) (k : Fin 3 → R)
    (Ds : Fin 281 → ZMod q) :
    𝔼 x : Fin 3 → R, 𝔼 Dh : Fin 281 → ZMod q,
      dist A DU (fun a => if a = h then x else k) (fun a => if a = h then Dh else Ds) h ^ 2 ≤
        τ ^ 2 := by
  have e : ∀ x Dh, dist A DU (fun a => if a = h then x else k)
      (fun a => if a = h then Dh else Ds) h =
        tvC (retained A DU k Ds 0) (tailF 0) (x, Dh) := fun x Dh => by
    simp only [dist, zmod2_add_one_ne, ite_true, ite_false]
  simp only [e]
  have hp := Finset.expect_product' (univ : Finset (Fin 3 → R))
    (univ : Finset (Fin 281 → ZMod q)) (fun x Dh => tvC (retained A DU k Ds 0) (tailF 0) (x, Dh) ^ 2)
  rw [Finset.univ_product_univ] at hp
  rw [← hp]
  have hm := SecondMoment.mean_sq_tv_coins (retained A DU k Ds 0) (tailF 0)
    (fun y y' hne v v' => RowCipher.tail_pairC 0 y y' hne v v')
  have e1 : (card Ret : ℝ) * card (Fin 281 → ZMod 8) = 360 ^ 1024 * 8 ^ 562 := by
    have := congrArg (Nat.cast : ℕ → ℝ) RowCipher.card_ret_mul
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have e2 : (card Tape : ℝ) = 133 ^ 1536 := by
    have := congrArg (Nat.cast : ℕ → ℝ) RowCipher.card_tape
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  rw [e1, e2] at hm
  have hτ : τ ^ 2 = (360 ^ 1024 * 8 ^ 562 : ℝ) / (4 * 133 ^ 1536) := by
    rw [τ, mul_pow, Real.sq_sqrt (by positivity)]
    generalize (360 ^ 1024 * 8 ^ 562 : ℝ) = a
    generalize (133 ^ 1536 : ℝ) = b
    ring
  rw [hτ]
  exact hm

theorem dist_nonneg (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) : 0 ≤ dist A DU k D h :=
  tvC_nonneg _ _ _

theorem dist_le_one (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (D : ZMod 2 → Fin 281 → ZMod q) (h : ZMod 2) : dist A DU k D h ≤ 1 :=
  tvC_le_one _ _ _

/-! ### The instance -/

/-- Tail hiding of the row cipher of `batch169`. -/
def rowHiding169 : RowHiding batch169 where
  Tail := Tail
  replaceTail := replaceTail
  dist := dist
  dist_nonneg := dist_nonneg
  dist_le_one := dist_le_one
  test_le A DU k μ D h f h0 h1 := by
    have e1 : average batch169.encLaw (fun e => f (batch169.encrypt A DU k μ D e)) =
        𝔼 c : EncCoins, f (encrypt A DU k μ D c) := average_uniform (X := EncCoins) _
    have e2 : average batch169.encLaw
        (fun e => 𝔼 v : Tail, f (replaceTail h (batch169.encrypt A DU k μ D e) v)) =
        𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v) :=
      average_uniform (X := EncCoins) _
    have := test_le A DU k μ D h f h0 h1
    rw [← e1, ← e2] at this
    exact this
  replace_label A DU k μ μ' D h e v hμ := replace_label A DU k μ μ' D h e v hμ
  τ := τ
  τ_nonneg := τ_nonneg
  mean_sq := mean_sq

theorem rowHiding169_dist : rowHiding169.dist = dist := rfl

theorem rowHiding169_τ : rowHiding169.τ = τ := rfl

/-- The hiding bound of `rowHiding169` is at most `2⁻²²⁸`. -/
theorem tau169_le : rowHiding169.τ ≤ 2 ^ (-228 : ℤ) := SecondMoment.tau_small

end EchoOT.BatchOT.Receiver.Hiding169
