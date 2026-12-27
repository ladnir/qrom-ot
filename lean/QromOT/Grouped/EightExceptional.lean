module

public import QromOT.Grouped.EightMatrix

/-! # A matrix event independent of the sibling keys and the rounding coins -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib Finset
open scoped Classical
set_option maxHeartbeats 180000
set_option exponentiation.threshold 6000

def Exceptional (A : Matrix) : Prop :=
  ∃ d : Triple, d ≠ 0 ∧ (∀ i, Small 204 (d i)) ∧ Bad d ∧ annihilates A d

private def code (b : Bool × Codes) := restore (if b.1 then c else -c) b.2

private theorem inclusion (A : Matrix) (h : Exceptional A) :
    ∃ b, code b ≠ 0 ∧ annihilates A (code b) := by
  obtain ⟨d,ne,sm,hv,he⟩ := h
  rcases hv with h|h
  · obtain ⟨f,rfl⟩ := encode c_sq (.inl rfl) d sm h
    exact ⟨(true,f),ne,he⟩
  · obtain ⟨f,rfl⟩ := encode neg_c_sq (.inr rfl) d sm h
    exact ⟨(false,f),ne,he⟩

private theorem cover_bound {X B D : Type} [Fintype X] [Fintype B]
    [Zero D] (p : X → Prop) (f : B → D) (event : X → D → Prop)
    [DecidablePred p] [∀ d, DecidablePred (fun x => event x d)]
    (den size : ℕ) (eq : Fintype.card B = size)
    (cover : ∀ x, p x → ∃ i, f i ≠ 0 ∧ event x (f i))
    (rate : ∀ d, d ≠ 0 → #{x | event x d} * den ≤ Fintype.card X) :
    #{x | p x} * den ≤ size * Fintype.card X := by
  let bad := fun b => univ.filter (fun x => f b ≠ 0 ∧ event x (f b))
  have sub : univ.filter p ⊆ univ.biUnion bad := by
    intro x h
    obtain ⟨b,hb⟩ := cover x (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul,← eq, ← card_univ, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b _
  by_cases h : f b = 0
  · simp [bad,h]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (rate _ h)
  exact fun x h => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp h).2.2⟩

private theorem code_size (a b : ℕ) :
    Fintype.card (Bool × (Fin a → Fin b → Fin 3 × Fin 3)) = 2*9^(b*a) := by
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_mul]

theorem count :
    #{A | Exceptional A} * q^512 ≤ (2*9^768) * Fintype.card Matrix := by
  have h : Fintype.card (Bool × Codes) = 2*9^768 :=
    (code_size 3 256).trans (congrArg (fun n : ℕ => 2*9^n) (by decide))
  exact cover_bound Exceptional code annihilates (q^512) (2*9^768) h inclusion both

private theorem scale (x y : ℕ) (h : x * q^512 ≤ (2*9^768) * y) :
    108 * x * 2^4930 ≤ y := by
  have num : (108:ℕ) * (2*9^768) * 2^4930 ≤ q^512 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < q^512)
  calc
    _ = 108 * (x * q^512) * 2^4930 := by rw [mul_right_comm, mul_assoc 108 x]
    _ ≤ 108 * ((2*9^768) * y) * 2^4930 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = y * (108 * (2*9^768) * 2^4930) := by rw [mul_comm (2 * 9^768),mul_left_comm 108 y, mul_assoc y]
    _ ≤ _ := Nat.mul_le_mul_left _ num

set_option maxRecDepth 1500 in
/-- Union allowance across as many as 108 groups. -/
theorem rare : 108 * #{A | Exceptional A} * 2^4930 ≤ Fintype.card Matrix :=
  scale #{A | Exceptional A} (Fintype.card Matrix) count

private theorem vanishing {s : ZMod q} (hs : s^2 = -1) (sign : s = c ∨ s = -c)
    (d p : Triple) (h : Vanishes hs d) (sm : Small 141 (inner p d)) :
    inner p d = 0 := by
  apply narrow_zero hs sign _ sm
  simp [inner,map_sum,show ∀ i, psi hs (d i) = 0 from h]

theorem balanced_of_small (A : Matrix) (good : ¬ Exceptional A)
    (x y : Triple) (hne : x ≠ y) (sd : ∀ i, Small 204 ((x-y) i))
    (left : Small 141 (inner A.1 (x-y))) (right : Small 141 (inner A.2 (x-y))) :
    Balanced (product x) (product y) := by
  apply balanced
  intro hb
  refine good ⟨x-y,sub_ne_zero.mpr hne,sd,hb,?_⟩
  rcases hb with h|h
  · exact ⟨vanishing c_sq (.inl rfl) _ _ h left,vanishing c_sq (.inl rfl) _ _ h right⟩
  · exact ⟨vanishing neg_c_sq (.inr rfl) _ _ h left,vanishing neg_c_sq (.inr rfl) _ _ h right⟩

end QromOT.BatchOT.Grouped.Eight.Ring
