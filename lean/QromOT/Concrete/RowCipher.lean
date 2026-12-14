module

public import QromOT.Concrete.Ring512
public import QromOT.Concrete.Rounding
public import QromOT.Concrete.Hamming281
public import QromOT.Algebra.SecondMoment

/-!
# The batch OT row ciphertext and hiding of one tail

The paragraph "The row ciphertext" of `sections/ot-batch-protocol.tex`. A tape `y ∈ R³` has
coefficients uniform in `{-66, …, 66}`; it is stored as `Tape = Fin 3 → Fin 512 → Fin 133`, the
entry `v` standing for the coefficient `v - 66` (`tapeR`). With `q = 65437` and
`R = ℤ_q[X]/(X⁵¹² + 1)` the row ciphertext is

  `U = Q₃₆₀(Aᵀy + D_U)`,  `V_a = Q₈([P_aᵀy]₂₈₁ + D_a) + 4 C(μ_a) mod 8`  (`a = 0, 1`),

with fresh rounding coins at every coordinate (`head`, `tailCt`, `rowCt`).

* `tail_pairC`: for distinct tapes, averaging over the target key, offset and two independent
  coin vectors makes the two target tails independent and uniform; this is the hypothesis
  `pairC` of `SecondMoment.mean_tv_coins`.
* `tail_hiding`: with the head and the sibling tail retained, the target tail is on average
  (over the target key and offset) within `½ √(360¹⁰²⁴ 8⁵⁶² / 133¹⁵³⁶) ≤ 2⁻²²⁸` of uniform.
  `tail_hiding_one` and `tail_hiding_zero` name the two choices of target branch.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.RowCipher

open Finset Cslib
open Fintype (card)
open scoped BigOperators
open QromOT.BatchOT.Ring512 (q R)

/-! ### Tapes -/

/-- An encryption tape: entry `v` stands for the coefficient `v - 66 ∈ {-66, …, 66}`. -/
abbrev Tape := Fin 3 → Fin 512 → Fin 133

/-- The integer coefficients `v - 66` of a tape. -/
def tapeZ (y : Tape) : Fin 3 → Fin 512 → ℤ := fun i j => ((y i j : ℕ) : ℤ) - 66

/-- The tape as an element of `R³`. -/
def tapeR (y : Tape) : Fin 3 → R := fun i => Negacyclic.ofCoeffs fun j => (tapeZ y i j : ZMod q)

theorem tapeR_coeffs (y : Tape) (i : Fin 3) (j : Fin 512) :
    (tapeR y i).coeffs j = (tapeZ y i j : ZMod q) := rfl

theorem card_tape : card Tape = 133 ^ 1536 := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul]

/-- Tape coefficients lie in `[-66, 66]`. -/
theorem tapeR_isSmall (y : Tape) (i : Fin 3) : Ring512.IsSmall 66 (tapeR y i) := by
  intro j
  refine ⟨tapeZ y i j, ?_, rfl⟩
  have h := (y i j).isLt
  simp only [tapeZ]
  rw [abs_le]
  constructor <;> push_cast <;> omega

theorem tapeR_injective : Function.Injective tapeR := by
  intro y y' h
  funext i j
  have h1 := congrArg (fun v : Fin 3 → R => (v i).coeffs j) h
  simp only [tapeR_coeffs, tapeZ] at h1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have a := (y i j).isLt
  have b := (y' i j).isLt
  obtain ⟨t, ht⟩ := h1
  have : t = 0 := by push_cast at ht; omega
  subst this
  apply Fin.ext
  push_cast at ht
  omega

/-! ### The ciphertext -/

/-- The 0/1 lift of the Hamming codeword of a label to `ℤ₈²⁸¹`. -/
def code (μ : Fin 272 → ZMod 2) : Fin 281 → ZMod 8 :=
  fun i => ((Hamming281.encode μ i).val : ZMod 8)

/-- The head `U = Q₃₆₀(Aᵀy + D_U)`, coefficientwise with coins `cH`. -/
def head (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) : Fin 2 → Fin 512 → ZMod 360 :=
  fun l => Rounding.Qvec 360 ((A.transpose.mulVec (tapeR y) + DU) l).coeffs (cH l)

/-- The tail `V = Q₈([Pᵀy]₂₈₁ + D) + 4 C(μ) mod 8` for key `P`, offset `D`, label `μ` and
coins `J`. -/
def tailCt (P : Fin 3 → R) (D : Fin 281 → ZMod q) (μ : Fin 272 → ZMod 2) (y : Tape)
    (J : Fin 281 → Fin 8) : Fin 281 → ZMod 8 :=
  Rounding.Qvec 8 (Ring512.tail (Ring512.inner P (tapeR y)) + D) J + 4 • code μ

/-- The row ciphertext `(U, V₀, V₁)` for two keys and two labels on one shared tape. -/
def rowCt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P₀ P₁ : Fin 3 → R)
    (D₀ D₁ : Fin 281 → ZMod q) (μ₀ μ₁ : Fin 272 → ZMod 2) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) (J₀ J₁ : Fin 281 → Fin 8) :
    (Fin 2 → Fin 512 → ZMod 360) × (Fin 281 → ZMod 8) × (Fin 281 → ZMod 8) :=
  (head A DU y cH, tailCt P₀ D₀ μ₀ y J₀, tailCt P₁ D₁ μ₁ y J₁)

/-! ### Pair uniformity of the target tail -/

/-- A target key: the branch key and its offset. -/
abbrev Key := (Fin 3 → R) × (Fin 281 → ZMod q)

/-- Target coins. -/
abbrev Cv := Fin 281 → Fin 8

/-- The target tail as a function of the target key, the tape and the target coins. -/
def tailF (μ : Fin 272 → ZMod 2) (k : Key) (y : Tape) (J : Cv) : Fin 281 → ZMod 8 :=
  tailCt k.1 k.2 μ y J

/-- Counting through a map all of whose fibres have size `card K / n`. -/
theorem card_filter_comp_mul {K Z C : Type*} [Fintype K] [Fintype Z] [Fintype C]
    [DecidableEq Z] (φ : K → Z) (n : ℕ) (hφ : ∀ z, #{k | φ k = z} * n = card K)
    (p : Z → C → Prop) [∀ z c, Decidable (p z c)] :
    #{x : K × C | p (φ x.1) x.2} * n = card K * #{x : Z × C | p x.1 x.2} := by
  classical
  have h1 : #{x : K × C | p (φ x.1) x.2} = ∑ z, #{k | φ k = z} * #{c | p z c} := by
    rw [card_eq_sum_card_fiberwise (f := fun x : K × C => φ x.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_product]
    congr 1
    ext ⟨k, c⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  have h2 : #{x : Z × C | p x.1 x.2} = ∑ z, #{c | p z c} := by
    rw [card_eq_sum_card_fiberwise (f := fun x : Z × C => x.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun z _ => ?_
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · rintro ⟨z', c⟩ hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨h, rfl⟩ := hx
      exact h
    · rintro ⟨z1, c1⟩ h1 ⟨z2, c2⟩ h2 hc
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      simp only at hc
      rw [h1.2, h2.2, hc]
    · intro c hc
      exact ⟨(z, c), by simpa using hc, rfl⟩
  rw [h1, h2, sum_mul, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_right_comm, hφ]

/-- **(A1)** For distinct tapes, averaging over the target key and offset and two independent
coin vectors, the two target tails are independent and uniform: the hypothesis `pairC` of
`SecondMoment.mean_tv_coins`. -/
theorem tail_pairC (μ : Fin 272 → ZMod 2) (y y' : Tape) (hne : y ≠ y')
    (v v' : Fin 281 → ZMod 8) :
    #{t : Key × Cv × Cv | tailF μ t.1 y t.2.1 = v ∧ tailF μ t.1 y' t.2.2 = v'} *
        card (Fin 281 → ZMod 8) ^ 2 = card Key * card Cv ^ 2 := by
  have hc : card (Fin 281 → ZMod 8) = card Cv := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hc, Nat.mul_right_cancel_iff (by positivity)]
  have key := card_filter_comp_mul (C := Cv × Cv)
    (Ring512.pairMap (tapeR y) (tapeR y')) (q ^ 562)
    (fun z => Ring512.tail_pair_fiber (tapeR_isSmall y) (tapeR_isSmall y')
      (tapeR_injective.ne hne) z.1 z.2)
    (fun z c => Rounding.Qvec 8 z.1 c.1 = v - 4 • code μ ∧
      Rounding.Qvec 8 z.2 c.2 = v' - 4 • code μ)
  have hq : #{x : ((Fin 281 → ZMod q) × (Fin 281 → ZMod q)) × Cv × Cv |
      Rounding.Qvec 8 x.1.1 x.2.1 = v - 4 • code μ ∧
        Rounding.Qvec 8 x.1.2 x.2.2 = v' - 4 • code μ} = q ^ (2 * 281) :=
    Rounding.Qvec_pair_uniform (q := q) (M := 8) (d := 281) _ _
  rw [hq, show 2 * 281 = 562 from rfl] at key
  have h0 : q ^ 562 ≠ 0 := pow_ne_zero _ (by norm_num)
  have key' := (Nat.mul_left_inj h0).1 key
  rw [← key']
  exact congrArg Finset.card (filter_congr fun t _ => by
    simp only [tailF, tailCt, Ring512.pairMap, eq_sub_iff_add_eq])

/-! ### Hiding the target tail -/

/-- Retained coins: head coins and sibling coins. -/
abbrev Cu := (Fin 2 → Fin 512 → Fin 360) × (Fin 281 → Fin 8)

/-- Retained output: head and sibling tail. -/
abbrev Ret := (Fin 2 → Fin 512 → ZMod 360) × (Fin 281 → ZMod 8)

/-- The retained part `(U, V')` of the row ciphertext: the head and the sibling tail for sibling
key `P'`, offset `D'` and label `μ'`. -/
def retained (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P' : Fin 3 → R)
    (D' : Fin 281 → ZMod q) (μ' : Fin 272 → ZMod 2) (y : Tape) (c : Cu) : Ret :=
  (head A DU y c.1, tailCt P' D' μ' y c.2)

theorem card_ret_mul : card Ret * card (Fin 281 → ZMod 8) = 360 ^ 1024 * 8 ^ 562 := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_mul, mul_assoc, ← pow_add]

/-- **(A2)** Tail hiding with the head and the sibling tail retained: on average over a
uniform target key and offset, the variation distance between the real law of
`((U, V'), V)` and the law with `V` replaced by an independent uniform vector is at most
`½ √(360¹⁰²⁴ 8⁵⁶² / 133¹⁵³⁶)`. -/
theorem tail_hiding (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P' : Fin 3 → R)
    (D' : Fin 281 → ZMod q) (μ' μ : Fin 272 → ZMod 2) :
    𝔼 k, SecondMoment.tvC (retained A DU P' D' μ') (tailF μ) k ≤
      (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536) := by
  have h := SecondMoment.mean_tv_coins (retained A DU P' D' μ') (tailF μ)
    (fun y y' hne v v' => tail_pairC μ y y' hne v v')
  have e1 : (card Ret : ℝ) * card (Fin 281 → ZMod 8) = 360 ^ 1024 * 8 ^ 562 := by
    have := congrArg (Nat.cast : ℕ → ℝ) card_ret_mul
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have e2 : (card Tape : ℝ) = 133 ^ 1536 := by
    have := congrArg (Nat.cast : ℕ → ℝ) card_tape
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  rwa [e1, e2] at h

/-- **(A2)**, numerically: at most `2⁻²²⁸`. -/
theorem tail_hiding_le (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P' : Fin 3 → R)
    (D' : Fin 281 → ZMod q) (μ' μ : Fin 272 → ZMod 2) :
    𝔼 k, SecondMoment.tvC (retained A DU P' D' μ') (tailF μ) k ≤ 2 ^ (-228 : ℤ) :=
  (tail_hiding A DU P' D' μ' μ).trans SecondMoment.tau_small

/-- Target branch `1`, sibling branch `0` (key `P₀`, offset `D₀`, label `μ₀`). -/
theorem tail_hiding_one (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P₀ : Fin 3 → R)
    (D₀ : Fin 281 → ZMod q) (μ₀ μ₁ : Fin 272 → ZMod 2) :
    𝔼 k, SecondMoment.tvC (retained A DU P₀ D₀ μ₀) (tailF μ₁) k ≤
      (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536) :=
  tail_hiding A DU P₀ D₀ μ₀ μ₁

/-- **(A3)** Target branch `0`, sibling branch `1` (key `P₁`, offset `D₁`, label `μ₁`). -/
theorem tail_hiding_zero (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P₁ : Fin 3 → R)
    (D₁ : Fin 281 → ZMod q) (μ₀ μ₁ : Fin 272 → ZMod 2) :
    𝔼 k, SecondMoment.tvC (retained A DU P₁ D₁ μ₁) (tailF μ₀) k ≤
      (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536) :=
  tail_hiding A DU P₁ D₁ μ₁ μ₀

end QromOT.BatchOT.RowCipher
