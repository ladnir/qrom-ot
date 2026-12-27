module

public import QromOT.Grouped.EightTape
public import QromOT.Concrete.RowCipher

/-! # From pairwise uniform products to the rounded-tail collision bound

The same target key is used in both products. Each product is independently
rounded into 308 base-four digits, then recoded by the systematic hint split.
The pairwise uniformity requirement is only invoked on equal side information.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Finset Cslib.Probability.PMF
open scoped BigOperators Classical

abbrev FieldVector := Fin 308 → ZMod 21613
abbrev Bins := Fin 308 → ZMod 4
abbrev Jitter := Fin 308 → Fin 4

def digitBits : ZMod 4 ≃ ZMod 2 × ZMod 2 :=
  Equiv.ofBijective (fun z : ZMod 4 => (↑z.val, ↑(z.val / 2))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨by decide,by simp⟩)

def pack : Bins ≃ Raw :=
  (Equiv.arrowCongr (Equiv.refl _) digitBits).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr
      ((Equiv.arrowCongr (finSumFinEquiv : Fin 272 ⊕ Fin 36 ≃ Fin 308).symm
        (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _))))

def roundTail (z : FieldVector) (r : Jitter) : Raw := pack (Rounding.Qvec 4 z r)

variable {K : Type} [Fintype K] (u v : K → FieldVector)

def Balanced : Prop :=
  ∀ z : FieldVector × FieldVector, #{k | (u k,v k) = z} * 21613^616 = Fintype.card K

set_option exponentiation.threshold 1100

private theorem twoBins (good : Balanced u v) (z : Bins) :
    #{x : K × Jitter × Jitter | Rounding.Qvec 4 (u x.1) x.2.1 = z ∧
      Rounding.Qvec 4 (v x.1) x.2.2 = z} = Fintype.card K := by
  have eq := RowCipher.card_filter_comp_mul (C := Jitter × Jitter)
    (fun k => (u k,v k)) (21613^616) good
    (fun w r => Rounding.Qvec 4 w.1 r.1 = z ∧ Rounding.Qvec 4 w.2 r.2 = z)
  have e := Rounding.Qvec_pair_uniform (q := 21613) (M := 4) (d := 308) z z
  rw [e,show 2 * 308 = 616 from rfl] at eq
  exact Nat.eq_of_mul_eq_mul_right (by positivity) eq

private theorem diagonal {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f g : X → Y) (n : ℕ) (h : ∀ y, #{x | f x = y ∧ g x = y} = n) :
    #{x | f x = g x} = Fintype.card Y * n := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _),
    ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun z _ => ?_)
  rw [← h z]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩

theorem count_equal (good : Balanced u v) :
    #{x : K × Jitter × Jitter | roundTail (u x.1) x.2.1 = roundTail (v x.1) x.2.2} =
      Fintype.card Jitter * Fintype.card K := by
  simp only [roundTail, Equiv.apply_eq_iff_eq]
  have eq : Fintype.card Jitter = Fintype.card Bins := by simp [Jitter,Bins]
  rw [eq]
  exact diagonal (fun x : K × Jitter × Jitter => Rounding.Qvec 4 (u x.1) x.2.1)
    (fun x => Rounding.Qvec 4 (v x.1) x.2.2) _ (twoBins u v good)

theorem pairAverage [Nonempty K] (good : Balanced u v) :
    average (uniformOfFintype K) (fun k =>
      average (uniformOfFintype Jitter) (fun r =>
        average (uniformOfFintype Jitter) (fun t =>
          if roundTail (u k) r = roundTail (v k) t then 1 else 0))) =
      (Fintype.card (Hint × Seed) : ℝ)⁻¹ := by
  have hc : Fintype.card (Hint × Seed) = Fintype.card Jitter := by
    simp only [Hint,Seed,Low,Parity,Bits,Jitter,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
    decide
  let f := fun x : K × Jitter × Jitter =>
    if roundTail (u x.1) x.2.1 = roundTail (v x.1) x.2.2 then (1:ℝ) else 0
  have sum : ∑ x, f x = (Fintype.card Jitter:ℝ) * Fintype.card K := by
    unfold f
    rw [← sum_filter,sum_const,count_equal u v good,nsmul_eq_mul,Nat.cast_mul,mul_one]
  simp only [average,uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← mul_sum, hc]
  rw [Fintype.sum_prod_type] at sum
  simp only [Fintype.sum_prod_type,f] at sum
  rw [sum]
  field_simp

end QromOT.BatchOT.Grouped.Eight
