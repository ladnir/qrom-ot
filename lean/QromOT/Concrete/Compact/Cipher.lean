module

public import QromOT.Concrete.Compact.Ring
public import QromOT.Concrete.RowCipher

/-!
# Hiding a branch of the compact row ciphertext

The head and sibling tail stay in the distinguishing experiment. The bound
holds pointwise in both encoded plaintexts, the public matrix, head offset,
sibling key and sibling offset. The mean square is over the target key and
target offset, as required by the two-address quantum oracle reduction.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Soft169.Cipher

open Finset Cslib
open Fintype (card)
open scoped BigOperators
open QromOT.BatchOT.Soft169.Ring (q R)

/-! ### Tapes -/

/-- An encryption tape: entry `v` stands for the coefficient `v - 32 ∈ {-32, …, 32}`. -/
abbrev Tape := Fin 3 → Fin 512 → Fin 65

/-- The integer coefficients `v - 32` of a tape. -/
def tapeZ (y : Tape) : Fin 3 → Fin 512 → ℤ := fun i j => ((y i j : ℕ) : ℤ) - 32

/-- The tape as an element of `R³`. -/
def tapeR (y : Tape) : Fin 3 → R := fun i => Negacyclic.ofCoeffs fun j => (tapeZ y i j : ZMod q)

theorem tapeR_coeffs (y : Tape) (i : Fin 3) (j : Fin 512) :
    (tapeR y i).coeffs j = (tapeZ y i j : ZMod q) := rfl

theorem card_tape : card Tape = 65 ^ 1536 := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul]

/-- Tape coefficients lie in `[-32, 32]`. -/
theorem tapeR_isSmall (y : Tape) (i : Fin 3) : Ring.IsSmall 32 (tapeR y i) := by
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

/-- The 0/1 lift of the input codeword to `ℤ₆³¹⁷`. -/
def code (μ : Fin 317 → ZMod 2) : Fin 317 → ZMod 6 :=
  fun i => ((μ i).val : ZMod 6)

/-- The head `U = Q₁₃₀(Aᵀy + D_U)`, coefficientwise with coins `cH`. -/
def head (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 130) : Fin 2 → Fin 512 → ZMod 130 :=
  fun l => Rounding.Qvec 130 ((A.transpose.mulVec (tapeR y) + DU) l).coeffs (cH l)

/-- The tail `V = Q₆([Pᵀy]₃₁₇ + D) + 3 C(μ) mod 6` for key `P`, offset `D`, label `μ` and
coins `J`. -/
def tailCt (P : Fin 3 → R) (D : Fin 317 → ZMod q) (μ : Fin 317 → ZMod 2) (y : Tape)
    (J : Fin 317 → Fin 6) : Fin 317 → ZMod 6 :=
  Rounding.Qvec 6 (Ring.tail (Ring.inner P (tapeR y)) + D) J + 3 • code μ

/-- The row ciphertext `(U, V₀, V₁)` for two keys and two labels on one shared tape. -/
def rowCt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P₀ P₁ : Fin 3 → R)
    (D₀ D₁ : Fin 317 → ZMod q) (μ₀ μ₁ : Fin 317 → ZMod 2) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 130) (J₀ J₁ : Fin 317 → Fin 6) :
    (Fin 2 → Fin 512 → ZMod 130) × (Fin 317 → ZMod 6) × (Fin 317 → ZMod 6) :=
  (head A DU y cH, tailCt P₀ D₀ μ₀ y J₀, tailCt P₁ D₁ μ₁ y J₁)

/-! ### Pair uniformity of the target tail -/

/-- A target key: the branch key and its offset. -/
abbrev Key := (Fin 3 → R) × (Fin 317 → ZMod q)

/-- Target coins. -/
abbrev Cv := Fin 317 → Fin 6

/-- The target tail as a function of the target key, the tape and the target coins. -/
def tailF (μ : Fin 317 → ZMod 2) (k : Key) (y : Tape) (J : Cv) : Fin 317 → ZMod 6 :=
  tailCt k.1 k.2 μ y J

/-- **(A1)** For distinct tapes, averaging over the target key and offset and two independent
coin vectors, the two target tails are independent and uniform: the hypothesis `pairC` of
`SecondMoment.mean_tv_coins`. -/
theorem tail_pairC (μ : Fin 317 → ZMod 2) (y y' : Tape) (hne : y ≠ y')
    (v v' : Fin 317 → ZMod 6) :
    #{t : Key × Cv × Cv | tailF μ t.1 y t.2.1 = v ∧ tailF μ t.1 y' t.2.2 = v'} *
        card (Fin 317 → ZMod 6) ^ 2 = card Key * card Cv ^ 2 := by
  have hc : card (Fin 317 → ZMod 6) = card Cv := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hc, Nat.mul_right_cancel_iff (by positivity)]
  have key := RowCipher.card_filter_comp_mul (C := Cv × Cv)
    (Ring.pairMap (tapeR y) (tapeR y')) (q ^ 634)
    (fun z => Ring.tail_pair_fiber (tapeR_isSmall y) (tapeR_isSmall y')
      (tapeR_injective.ne hne) z.1 z.2)
    (fun z c => Rounding.Qvec 6 z.1 c.1 = v - 3 • code μ ∧
      Rounding.Qvec 6 z.2 c.2 = v' - 3 • code μ)
  have hq : #{x : ((Fin 317 → ZMod q) × (Fin 317 → ZMod q)) × Cv × Cv |
      Rounding.Qvec 6 x.1.1 x.2.1 = v - 3 • code μ ∧
        Rounding.Qvec 6 x.1.2 x.2.2 = v' - 3 • code μ} = q ^ (2 * 317) :=
    Rounding.Qvec_pair_uniform (q := q) (M := 6) (d := 317) _ _
  rw [hq, show 2 * 317 = 634 from rfl] at key
  have h0 : q ^ 634 ≠ 0 := pow_ne_zero _ (by norm_num)
  have key' := (Nat.mul_left_inj h0).1 key
  rw [← key']
  exact congrArg Finset.card (filter_congr fun t _ => by
    simp only [tailF, tailCt, Ring.pairMap, eq_sub_iff_add_eq])

/-! ### Hiding the target tail -/

/-- Retained coins: head coins and sibling coins. -/
abbrev Cu := (Fin 2 → Fin 512 → Fin 130) × (Fin 317 → Fin 6)

/-- Retained output: head and sibling tail. -/
abbrev Ret := (Fin 2 → Fin 512 → ZMod 130) × (Fin 317 → ZMod 6)

/-- The retained part `(U, V')` of the row ciphertext: the head and the sibling tail for sibling
key `P'`, offset `D'` and label `μ'`. -/
def retained (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P' : Fin 3 → R)
    (D' : Fin 317 → ZMod q) (μ' : Fin 317 → ZMod 2) (y : Tape) (c : Cu) : Ret :=
  (head A DU y c.1, tailCt P' D' μ' y c.2)

theorem card_ret_mul : card Ret * card (Fin 317 → ZMod 6) = 130 ^ 1024 * 6 ^ 634 := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_mul, mul_assoc, ← pow_add]

/-- The integer certificate for the mean-square hiding bound. -/
theorem bins_mul_le_tapes :
    (130 : ℕ) ^ 1024 * 6 ^ 634 * 2 ^ 420 ≤ 65 ^ 1536 := by decide +kernel

set_option exponentiation.threshold 2000 in
/-- Replacing the target tail by uniform while keeping the shared head and sibling
tail has mean-square statistical distance at most 2⁻⁴²², for every pair of bit words. -/
theorem mean_sq_tail_hiding (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R)
    (P' : Fin 3 → R) (D' : Fin 317 → ZMod q) (μ' μ : Fin 317 → ZMod 2) :
    𝔼 k, SecondMoment.tvC (retained A DU P' D' μ') (tailF μ) k ^ 2 ≤
      1 / (2 : ℝ) ^ 422 := by
  apply (SecondMoment.mean_sq_tv_coins (retained A DU P' D' μ') (tailF μ)
    (fun y y' hne v v' => tail_pairC μ y y' hne v v')).trans
  rw [← Nat.cast_mul, card_ret_mul, card_tape, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by decide +kernel :
    (130^1024 * 6^634 : ℕ) * 2^422 ≤ 1 * (4 * 65^1536))

end QromOT.BatchOT.Soft169.Cipher
