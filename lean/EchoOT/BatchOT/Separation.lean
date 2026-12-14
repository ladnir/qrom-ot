module

public import EchoOT.BatchOT.PassingSet
public import EchoOT.BatchOT.CheckCode
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Separation of choice vectors by fresh checks

A malicious sender fixes the effective labels `c0 i` and `c0 i + D i` of each raw row. The
receiver then reveals fresh coins `(β, g)`: one field multiplier `β j` and one tag oracle
`g j` per check. Check `j` combines the rows with the binary column `col β j`, obtained by
packing each unit vector into `k` field elements and taking the check bit at the point `t j`.

`PassingSet.passing_affine` needs every pair of choices that `NeedsSeparation` to be
`Separated`. For one pair this fails for at most a `(7/8) ^ (m - 2 (k - 1))` fraction of the
coins (`pair_escape`), and by a union bound over the `C(2^N, 2)` unordered pairs for at most a
`C(2^N, 2) · (7/8) ^ (m - 2 (k - 1))` fraction (`all_pairs_separated`). Outside this bad set
the passing set is affine (`affine_outside_bad`). All probabilities are stated as counts.
-/

@[expose] public section

namespace EchoOT.BatchOT.Separation

open Finset CheckCode

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] [Fintype L] [DecidableEq L]
variable (π : L →ₗ[ZMod 2] ZMod 2)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k m : ℕ}
variable (pack : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k → F)) (t : Fin m → F)
variable (c0 D : ι → L)

/-- Check column `j` as a binary vector over the raw rows. -/
noncomputable def col (β : Fin m → F) (j : Fin m) : ι → ZMod 2 :=
  fun i => checkBit (β j) (t j) (pack (Pi.single i 1))

omit [Fintype F] [Fintype L] [DecidableEq L] in
theorem dot_col (β : Fin m → F) (j : Fin m) (x : ι → ZMod 2) :
    dot (col pack t β j) x = checkBit (β j) (t j) (pack x) := by
  have h := LinearMap.pi_apply_eq_sum_univ ((checkFun (β j) (t j)).comp pack) x
  simp only [LinearMap.comp_apply, checkFun_apply] at h
  rw [h, dot]
  refine sum_congr rfl fun i _ => ?_
  have e : (fun l => if i = l then (1 : ZMod 2) else 0) = Pi.single i 1 := by
    funext l; simp [Pi.single_apply, eq_comm]
  rw [smul_eq_mul, e, col, mul_comm]

/-- The fresh coins `(β, g)` revealed by the receiver. -/
abbrev Coins (F L : Type*) (m : ℕ) := (Fin m → F) × (Fin m → ZMod 2 → L → ZMod 2)

/-- The vector `i ↦ (b i + b' i) · φ (D i)`; for `φ = π` it is the paper's `p`, for the
auxiliary functional `μ` it is `q`. -/
def diffVec (φ : L →ₗ[ZMod 2] ZMod 2) (b b' : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => (b + b') i * φ (D i)

/-! ### (S1) Vectors from a pair that needs separation -/

theorem zmod2_add_of_ne : ∀ {x y : ZMod 2}, x ≠ y → x + y = 1 := by decide

omit [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] in
theorem exists_row_of_mem_span {φ : L →ₗ[ZMod 2] ZMod 2} {b b' : ι → ZMod 2} {z : L}
    (hz : z ∈ Submodule.span (ZMod 2) (D '' {i | b i ≠ b' i})) (hφ : φ z ≠ 0) :
    ∃ i, b i ≠ b' i ∧ φ (D i) ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ
  have hle : Submodule.span (ZMod 2) (D '' {i | b i ≠ b' i}) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  exact hle hz

omit [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] in
/-- (S1) A pair that needs separation gives a functional `μ` with `q ≠ 0` and `p ≠ q`. -/
theorem needs_gives_vectors {b b' : ι → ZMod 2} (h : NeedsSeparation π D b b') :
    ∃ μ : L →ₗ[ZMod 2] ZMod 2, diffVec D μ b b' ≠ 0 ∧ diffVec D π b b' ≠ diffVec D μ b b' := by
  obtain ⟨z, hz, hz0, hπz⟩ := h
  obtain ⟨μ, hμ⟩ : ∃ μ : Module.Dual (ZMod 2) L, μ z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz0 ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) z).mp hc)
  refine ⟨μ, fun hq => ?_, fun hpq => ?_⟩
  · obtain ⟨i, hi, hμi⟩ := exists_row_of_mem_span D hz hμ
    have := congrFun hq i
    simp only [diffVec, Pi.add_apply, zmod2_add_of_ne hi, one_mul, Pi.zero_apply] at this
    exact hμi this
  · have h1 : (π + μ) z ≠ 0 := by simpa [hπz] using hμ
    obtain ⟨i, hi, hi'⟩ := exists_row_of_mem_span D hz h1
    have := congrFun hpq i
    simp only [diffVec, Pi.add_apply, zmod2_add_of_ne hi, one_mul] at this
    apply hi'
    rw [LinearMap.add_apply, this, zmod2_add_self]

/-! ### (S2) The difference of two check labels -/

omit [Fintype F] [Fintype L] [DecidableEq L] in
/-- (S2) The two check labels differ by the combination of the `D i` on the disagreeing rows. -/
theorem label_diff (β : Fin m → F) (j : Fin m) (b b' : ι → ZMod 2) :
    checkLabel (col pack t β) c0 D j b - checkLabel (col pack t β) c0 D j b' =
      ∑ i, (col pack t β j i * (b + b') i) • D i := by
  have hb : b = b' + (b + b') := by
    rw [add_comm b', add_assoc, add_self_eq_zero_of_zmod2, add_zero]
  unfold checkLabel
  conv_lhs => rw [hb]
  rw [mix_eff_add, add_sub_cancel_left]

omit [Fintype F] [Fintype L] [DecidableEq L] in
/-- (S2) A functional `φ` of the label difference is the check bit of `diffVec φ`. -/
theorem map_label_diff (φ : L →ₗ[ZMod 2] ZMod 2) (β : Fin m → F) (j : Fin m)
    (b b' : ι → ZMod 2) :
    φ (checkLabel (col pack t β) c0 D j b - checkLabel (col pack t β) c0 D j b') =
      checkBit (β j) (t j) (pack (diffVec D φ b b')) := by
  rw [label_diff, map_sum, ← dot_col, dot]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, diffVec, mul_assoc]

/-! ### (S3) The pattern `(0, 1)` puts two distinct labels in one slot -/

omit [Fintype F] [Fintype L] [DecidableEq L] in
/-- (S3) If check `j` has bit `0` on `p` and bit `1` on `q`, the two check labels share a slot
and differ; a tag oracle that differs on them separates the pair. -/
theorem separated_at_of_pattern (μ : L →ₗ[ZMod 2] ZMod 2) {β : Fin m → F} {j : Fin m}
    {b b' : ι → ZMod 2}
    (hp : checkBit (β j) (t j) (pack (diffVec D π b b')) = 0)
    (hq : checkBit (β j) (t j) (pack (diffVec D μ b b')) = 1) :
    π (checkLabel (col pack t β) c0 D j b) = π (checkLabel (col pack t β) c0 D j b') ∧
      checkLabel (col pack t β) c0 D j b ≠ checkLabel (col pack t β) c0 D j b' ∧
      ∀ g : Fin m → ZMod 2 → L → ZMod 2,
        g j (π (checkLabel (col pack t β) c0 D j b)) (checkLabel (col pack t β) c0 D j b) ≠
          g j (π (checkLabel (col pack t β) c0 D j b')) (checkLabel (col pack t β) c0 D j b') →
        Separated π (col pack t β) g c0 D b b' := by
  have h1 := map_label_diff pack t c0 D π β j b b'
  rw [hp, map_sub, sub_eq_zero] at h1
  have h2 := map_label_diff pack t c0 D μ β j b b'
  rw [hq] at h2
  have hne : checkLabel (col pack t β) c0 D j b ≠ checkLabel (col pack t β) c0 D j b' := by
    intro e
    rw [e, sub_self, map_zero] at h2
    exact zero_ne_one h2
  exact ⟨h1, hne, fun g hg => ⟨j, h1, hne, hg⟩⟩

/-! ### (S4) One check -/

/-- Check `j` alone, with per-check coins `(βj, gj)`, separates `b` and `b'`. -/
def Witness (j : Fin m) (b b' : ι → ZMod 2) (ω : F × (ZMod 2 → L → ZMod 2)) : Prop :=
  π (checkLabel (col pack t fun _ => ω.1) c0 D j b) =
      π (checkLabel (col pack t fun _ => ω.1) c0 D j b') ∧
    checkLabel (col pack t fun _ => ω.1) c0 D j b ≠
      checkLabel (col pack t fun _ => ω.1) c0 D j b' ∧
    ω.2 (π (checkLabel (col pack t fun _ => ω.1) c0 D j b))
        (checkLabel (col pack t fun _ => ω.1) c0 D j b) ≠
      ω.2 (π (checkLabel (col pack t fun _ => ω.1) c0 D j b'))
        (checkLabel (col pack t fun _ => ω.1) c0 D j b')

omit [Fintype F] [Fintype L] [DecidableEq L] in
/-- Separation is witnessed by one check, which only sees that check's coins. -/
theorem separated_iff_witness (β : Fin m → F) (g : Fin m → ZMod 2 → L → ZMod 2)
    (b b' : ι → ZMod 2) :
    Separated π (col pack t β) g c0 D b b' ↔ ∃ j, Witness π pack t c0 D j b b' (β j, g j) :=
  Iff.rfl

omit [AddCommGroup L] [Module (ZMod 2) L] in
/-- Exactly half of the tag oracles agree on two distinct labels in one slot. -/
theorem card_agree (s : ZMod 2) {x x' : L} (hx : x ≠ x') :
    (univ.filter fun g : ZMod 2 → L → ZMod 2 => g s x = g s x').card * 2 =
      Fintype.card (ZMod 2 → L → ZMod 2) := by
  set δ : ZMod 2 → L → ZMod 2 := Pi.single s (Pi.single x 1)
  have hδx : ∀ g : ZMod 2 → L → ZMod 2, (g + δ) s x = g s x + 1 := by
    intro g; simp [δ]
  have hδx' : ∀ g : ZMod 2 → L → ZMod 2, (g + δ) s x' = g s x' := by
    intro g; simp [δ, Ne.symm hx]
  have hδδ : ∀ g : ZMod 2 → L → ZMod 2, g + δ + δ = g := by
    intro g; rw [add_assoc, add_self_eq_zero_of_zmod2, add_zero]
  have key : ∀ a c : ZMod 2, a + 1 = c ↔ ¬ a = c := by decide
  have key2 : ∀ a c : ZMod 2, a = c → ¬ a + 1 = c := by decide
  have hc : (univ.filter fun g : ZMod 2 → L → ZMod 2 => ¬ g s x = g s x').card =
      (univ.filter fun g : ZMod 2 → L → ZMod 2 => g s x = g s x').card := by
    refine card_bij' (fun g _ => g + δ) (fun g _ => g + δ) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [hδx, hδx']
      exact (key _ _).2 hg
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [hδx, hδx']
      exact key2 _ _ hg
    · intro g _; exact hδδ g
    · intro g _; exact hδδ g
  have := card_filter_add_card_filter_not (s := univ)
    (fun g : ZMod 2 → L → ZMod 2 => g s x = g s x')
  rw [card_univ] at this
  omega

open scoped Classical in
/-- (S4) At a good point, check `j` fails to witness separation for at most `7/8` of its
coins. -/
theorem single_check_escape (μ : L →ₗ[ZMod 2] ZMod 2) (j : Fin m) (b b' : ι → ZMod 2)
    (hq : evalPoly (pack (diffVec D μ b b')) (t j) ≠ 0)
    (hpq : evalPoly (pack (diffVec D π b b')) (t j) ≠ evalPoly (pack (diffVec D μ b b')) (t j)) :
    8 * (univ.filter fun ω : F × (ZMod 2 → L → ZMod 2) =>
        ¬ Witness π pack t c0 D j b b' ω).card ≤
      7 * Fintype.card (F × (ZMod 2 → L → ZMod 2)) := by
  set G := ZMod 2 → L → ZMod 2
  set P := univ.filter fun βj : F => checkBit βj (t j) (pack (diffVec D π b b')) = 0 ∧
    checkBit βj (t j) (pack (diffVec D μ b b')) = 1
  have hP : Fintype.card F ≤ 4 * P.card := pattern_at_good hq hpq
  have fib : ∀ βj : F, 2 * (univ.filter fun g : G => ¬ Witness π pack t c0 D j b b' (βj, g)).card
      + (if βj ∈ P then Fintype.card G else 0) ≤ 2 * Fintype.card G := by
    intro βj
    split_ifs with hβ
    · simp only [P, mem_filter, mem_univ, true_and] at hβ
      obtain ⟨hslot, hne, -⟩ :=
        separated_at_of_pattern π pack t c0 D μ (β := fun _ => βj) (j := j) hβ.1 hβ.2
      have heq : (univ.filter fun g : G => ¬ Witness π pack t c0 D j b b' (βj, g)) =
          univ.filter fun g : G =>
            g (π (checkLabel (col pack t fun _ => βj) c0 D j b))
              (checkLabel (col pack t fun _ => βj) c0 D j b) =
            g (π (checkLabel (col pack t fun _ => βj) c0 D j b))
              (checkLabel (col pack t fun _ => βj) c0 D j b') := by
        refine filter_congr fun g _ => ?_
        unfold Witness
        constructor
        · intro h
          by_contra h'
          exact h ⟨hslot, hne, by rwa [← hslot]⟩
        · rintro h ⟨-, -, h'⟩
          rw [← hslot] at h'
          exact h' h
      rw [heq]
      have h2 : (univ.filter fun g : G =>
            g (π (checkLabel (col pack t fun _ => βj) c0 D j b))
              (checkLabel (col pack t fun _ => βj) c0 D j b) =
            g (π (checkLabel (col pack t fun _ => βj) c0 D j b))
              (checkLabel (col pack t fun _ => βj) c0 D j b')).card * 2 = Fintype.card G := by
        convert card_agree (π (checkLabel (col pack t fun _ => βj) c0 D j b)) hne
      omega
    · rw [add_zero]
      exact Nat.mul_le_mul_left 2 (card_le_univ _)
  have hsplit : (univ.filter fun ω : F × G => ¬ Witness π pack t c0 D j b b' ω).card =
      ∑ βj : F, (univ.filter fun g : G => ¬ Witness π pack t c0 D j b b' (βj, g)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  have hite : ∑ βj : F, (if βj ∈ P then Fintype.card G else 0) = P.card * Fintype.card G := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    congr 2
    ext; simp
  have hsum := sum_le_sum (s := univ) fun βj _ => fib βj
  rw [sum_add_distrib, ← mul_sum, hite, sum_const, card_univ, smul_eq_mul] at hsum
  rw [Fintype.card_prod, ← hsplit] at *
  have := Nat.mul_le_mul_right (Fintype.card G) hP
  nlinarith

/-! ### (S5) One pair -/

open scoped Classical in
/-- (S5) A pair that needs separation escapes all checks with probability at most
`(7/8) ^ (m - 2 (k - 1))`. -/
theorem pair_escape (hpack : Function.Injective pack) (ht : Function.Injective t)
    {b b' : ι → ZMod 2} (h : NeedsSeparation π D b b') :
    (univ.filter fun ω : Coins F L m => ¬ Separated π (col pack t ω.1) ω.2 c0 D b b').card *
        8 ^ (m - 2 * (k - 1)) ≤
      7 ^ (m - 2 * (k - 1)) * Fintype.card (Coins F L m) := by
  obtain ⟨μ, hq, hpq⟩ := needs_gives_vectors π D h
  have hq' : pack (diffVec D μ b b') ≠ 0 := fun e => hq (hpack (by rw [e, map_zero]))
  have hpq' : pack (diffVec D π b b') ≠ pack (diffVec D μ b b') := fun e => hpq (hpack e)
  have hgood := good_positions hq' hpq' ht
  obtain ⟨good, hsub, hcard⟩ := exists_subset_card_eq (n := m - 2 * (k - 1)) (by omega : _ ≤
    (univ.filter fun j => evalPoly (pack (diffVec D μ b b')) (t j) ≠ 0 ∧
      evalPoly (pack (diffVec D π b b')) (t j) ≠ evalPoly (pack (diffVec D μ b b')) (t j)).card)
  have key := card_pi_avoid_le (Ω := fun _ : Fin m => F × (ZMod 2 → L → ZMod 2)) good
    (fun j ω => Witness π pack t c0 D j b b' ω) (c := 7) (d := 8) (fun j hj => by
      have := (mem_filter.mp (hsub hj)).2
      exact single_check_escape π pack t c0 D μ j b b' this.1 this.2)
  rw [hcard] at key
  have hprod : ∏ _j : Fin m, Fintype.card (F × (ZMod 2 → L → ZMod 2)) =
      Fintype.card (Coins F L m) := by
    simp [Fintype.card_prod, prod_const, mul_pow]
  rw [hprod] at key
  refine le_trans (Nat.mul_le_mul_right _ ?_) key
  refine card_le_card_of_injOn (fun ω : Coins F L m => fun j => (ω.1 j, ω.2 j)) ?_ ?_
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
    rw [separated_iff_witness] at hω
    intro j _ hw
    exact hω ⟨j, hw⟩
  · intro ω₁ _ ω₂ _ e
    have := congrFun e
    exact Prod.ext (funext fun j => (Prod.ext_iff.mp (this j)).1)
      (funext fun j => (Prod.ext_iff.mp (this j)).2)

/-! ### (S6) All pairs -/

omit [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] in
theorem needsSeparation_comm {b b' : ι → ZMod 2} :
    NeedsSeparation π D b b' ↔ NeedsSeparation π D b' b := by
  simp only [NeedsSeparation, ne_comm]

omit [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] in
theorem not_needsSeparation_self (b : ι → ZMod 2) : ¬ NeedsSeparation π D b b := by
  rintro ⟨z, hz, hz0, -⟩
  simp at hz
  exact hz0 hz

omit [Fintype L] [DecidableEq L] [DecidableEq ι] in
theorem separated_comm {J : Type*} (a : J → ι → ZMod 2) (g : J → ZMod 2 → L → ZMod 2)
    {b b' : ι → ZMod 2} :
    Separated π a g c0 D b b' ↔ Separated π a g c0 D b' b := by
  unfold Separated
  refine exists_congr fun j => ?_
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h2.symm, h3.symm⟩

open scoped Classical in
/-- (S6) Union bound: some pair that needs separation escapes with probability at most
`C(2^N, 2) · (7/8) ^ (m - 2 (k - 1))`. -/
theorem all_pairs_separated (hpack : Function.Injective pack) (ht : Function.Injective t) :
    (univ.filter fun ω : Coins F L m => ∃ b b', NeedsSeparation π D b b' ∧
        ¬ Separated π (col pack t ω.1) ω.2 c0 D b b').card * 8 ^ (m - 2 * (k - 1)) ≤
      Nat.choose (2 ^ Fintype.card ι) 2 * 7 ^ (m - 2 * (k - 1)) * Fintype.card (Coins F L m) := by
  set n := m - 2 * (k - 1)
  let Bad : Finset (ι → ZMod 2) → Finset (Coins F L m) := fun s =>
    univ.filter fun ω => ∃ b ∈ s, ∃ b' ∈ s, NeedsSeparation π D b b' ∧
      ¬ Separated π (col pack t ω.1) ω.2 c0 D b b'
  have hcover : (univ.filter fun ω : Coins F L m => ∃ b b', NeedsSeparation π D b b' ∧
      ¬ Separated π (col pack t ω.1) ω.2 c0 D b b') ⊆
      (powersetCard 2 (univ : Finset (ι → ZMod 2))).biUnion Bad := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨b, b', hn, hs⟩ := hω
    have hne : b ≠ b' := by
      rintro rfl
      exact not_needsSeparation_self π D b hn
    rw [mem_biUnion]
    refine ⟨{b, b'}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩, ?_⟩
    simp only [Bad, mem_filter, mem_univ, true_and]
    exact ⟨b, by simp, b', by simp, hn, hs⟩
  have hBad : ∀ s ∈ powersetCard 2 (univ : Finset (ι → ZMod 2)),
      (Bad s).card * 8 ^ n ≤ 7 ^ n * Fintype.card (Coins F L m) := by
    intro s hs
    obtain ⟨b, b', -, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    by_cases hn : NeedsSeparation π D b b'
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (pair_escape π pack t c0 D hpack ht hn)
      intro ω hω
      simp only [Bad, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hω ⊢
      obtain ⟨x, hx, y, hy, hxy, hsep⟩ := hω
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (not_needsSeparation_self π D _)
      · exact hsep
      · exact fun h => hsep ((separated_comm π c0 D _ _).1 h)
      · exact absurd hxy (not_needsSeparation_self π D _)
    · have hempty : Bad {b, b'} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        simp only [Bad, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hω
        obtain ⟨x, hx, y, hy, hxy, -⟩ := hω
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact not_needsSeparation_self π D _ hxy
        · exact hn hxy
        · exact hn ((needsSeparation_comm π D).1 hxy)
        · exact not_needsSeparation_self π D _ hxy
      rw [hempty, card_empty, zero_mul]
      exact Nat.zero_le _
  calc _ ≤ (∑ s ∈ powersetCard 2 (univ : Finset (ι → ZMod 2)), (Bad s).card) * 8 ^ n :=
        Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ s ∈ powersetCard 2 (univ : Finset (ι → ZMod 2)), (Bad s).card * 8 ^ n := sum_mul ..
    _ ≤ ∑ s ∈ powersetCard 2 (univ : Finset (ι → ZMod 2)),
          7 ^ n * Fintype.card (Coins F L m) := sum_le_sum hBad
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_assoc]
        simp

/-! ### (S7) Outside the bad set the passing set is affine -/

open scoped Classical in
/-- (S7) For coins outside the bad set of `all_pairs_separated`, the passing set is affine. -/
theorem affine_outside_bad (hD : ∀ i, D i ≠ 0) {ω : Coins F L m}
    (hω : ω ∉ univ.filter fun ω : Coins F L m => ∃ b b', NeedsSeparation π D b b' ∧
        ¬ Separated π (col pack t ω.1) ω.2 c0 D b b')
    (T : Fin m → ZMod 2 → ZMod 2) {bstar : ι → ZMod 2}
    (hb : Passes π (col pack t ω.1) ω.2 T c0 D bstar) :
    ∃ K : Submodule (ZMod 2) (ι → ZMod 2),
      (∀ b, Passes π (col pack t ω.1) ω.2 T c0 D b ↔ b - bstar ∈ K) ∧
      (K ≠ ⊥ → ∃ Dstar, π Dstar = 1 ∧ ∀ w, w ∈ K ↔
        (∀ i, w i ≠ 0 → D i = Dstar) ∧ ∀ j, dot (col pack t ω.1 j) w = 1 →
          T j (π (checkLabel (col pack t ω.1) c0 D j bstar) + 1) =
            ω.2 j (π (checkLabel (col pack t ω.1) c0 D j bstar) + 1)
              (checkLabel (col pack t ω.1) c0 D j bstar + Dstar)) := by
  have hsep : ∀ b b', NeedsSeparation π D b b' → Separated π (col pack t ω.1) ω.2 c0 D b b' := by
    intro b b' hn
    by_contra hs
    exact hω (mem_filter.mpr ⟨mem_univ _, b, b', hn, hs⟩)
  exact passing_affine hD hsep hb

/-! ### (S8) The tweak term -/

open scoped Classical in
omit [DecidableEq ι] in
/-- (S8) At most `|ι|` even tweaks `Γ` make some `D0 i + Γ` vanish. -/
theorem zero_difference (D0 : ι → L) :
    (univ.filter fun Γ : LinearMap.ker π => ∃ i, D0 i + (Γ : L) = 0).card ≤
      Fintype.card ι := by
  calc _ = ((univ.filter fun Γ : LinearMap.ker π => ∃ i, D0 i + (Γ : L) = 0).map
        (Function.Embedding.subtype _)).card := (card_map _).symm
    _ ≤ (univ.image fun i => -D0 i).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hx
        obtain ⟨Γ, ⟨i, hi⟩, rfl⟩ := hx
        exact mem_image.mpr ⟨i, mem_univ _, add_eq_zero_iff_neg_eq.mp hi⟩
    _ ≤ Fintype.card ι := card_image_le.trans (by simp)

open scoped Classical in
omit [DecidableEq L] in
/-- (S8) A surjective public bit has a kernel of half the size. -/
theorem card_ker (hπ : Function.Surjective π) :
    2 * Fintype.card (LinearMap.ker π) = Fintype.card L := by
  obtain ⟨x, hx⟩ := hπ 1
  have hk : Fintype.card (LinearMap.ker π) = (univ.filter fun y : L => π y = 0).card := by
    rw [Fintype.card_subtype]
    simp [LinearMap.mem_ker]
  have hc : (univ.filter fun y : L => ¬ π y = 0).card = (univ.filter fun y : L => π y = 0).card := by
    have hxx : ∀ y : L, y + x + x = y := fun y => by
      rw [add_assoc, add_self_eq_zero_of_zmod2, add_zero]
    have key : ∀ a : ZMod 2, ¬ a = 0 ↔ a + 1 = 0 := by decide
    have key2 : ∀ a : ZMod 2, a = 0 → ¬ a + 1 = 0 := by decide
    refine card_bij' (fun y _ => y + x) (fun y _ => y + x) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, map_add, hx] at hy ⊢
      exact (key _).1 hy
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, map_add, hx] at hy ⊢
      exact key2 _ hy
    · intro y _; exact hxx y
    · intro y _; exact hxx y
  have := card_filter_add_card_filter_not (s := univ) (fun y : L => π y = 0)
  rw [card_univ] at this
  omega

end EchoOT.BatchOT.Separation
