import QromOT.Grouped.WalshPass
import QromOT.Grouped.WalshHash

/-! # The correction bound for the actual set of passing choices -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


open Cslib.Probability Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {G I L A J U : Type} [Fintype G] [Fintype I] [Fintype A] [Fintype J] [Fintype U]
    [DecidableEq G] [DecidableEq I] [AddCommGroup L] [Module (ZMod 2) L]
    {π : L →ₗ[ZMod 2] ZMod 2} {a : J → Cube (G × I)}
    {g : J → ZMod 2 → L → ZMod 2} {T : J → ZMod 2 → ZMod 2}
    {c : G → A → I → L}
    {n d : ℕ} (idx : (Fin n ⊕ Fin d) ≃ G × I)

omit [Fintype J] in
theorem represents_slots (hc : ∀ i, Function.Injective (c i))
    (hs : Separates π a g (selected c)) :
    Represents (fun b : ↥(passing π a g T c) => π ∘ selected c b.val ∘ idx)
      (fun x => ind (rangeSlots π a g T c) (x ∘ idx.symm)) := by
  intro h
  let E := idx.arrowCongr (Equiv.refl (ZMod 2))
  let ι := fun b : ↥(passing π a g T c) => π ∘ selected c b.val
  have hi : Function.Injective ι := by
    intro u v he
    apply passing_encoding idx hc hs
    exact congrArg (fun x => x ∘ idx) he
  calc
    _ = ∑ y, ind (rangeSlots π a g T c) y * h (y ∘ idx) := by
      apply Fintype.sum_equiv E
      intro x
      change _ = ind _ (x ∘ idx.symm) * h ((x ∘ idx.symm) ∘ idx)
      simp [Function.comp_assoc]
    _ = ∑ y ∈ univ.image ι, h (y ∘ idx) := by
      simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
      rfl
    _ = _ := sum_image hi.injOn

def correctionLoss (I : Type) [Fintype I] (d : ℕ) : ℝ :=
  ((2:ℝ)^d)⁻¹ ^ ((1:ℝ) / order I) / 2

theorem passing_bound [Nonempty U] (B : OutputFamily n d U)
    (hc : ∀ i, Function.Injective (c i)) (hs : Separates π a g (selected c))
    (hsize : Fintype.card (G → A) = 2^(n+d))
    (hl : ((Fintype.card A + 1)^2 / 4)^Fintype.card G < (passing π a g T c).card ^ 2)
    [Nonempty ↥(passing π a g T c)] (σ : Bits n) :
    ((passing π a g T c).card : ℝ) / Fintype.card (G → A) *
      dist ((𝒰 U).bind fun u => ((𝒰 ↥(passing π a g T c)).map fun b =>
        σ + B.map u (π ∘ selected c b.val ∘ idx)).map (u, ·))
        ((𝒰 U).bind fun u => (𝒰 (Bits n)).map (u, ·)) ≤ correctionLoss I d := by
  let b : ↥(passing π a g T c) := Classical.ofNonempty
  obtain ⟨hd,he⟩ := (extract_or_small (T := T) (Fintype.equivFin _) hc hs (anchor := b.val)
    (mem_filter.mp b.property).2).resolve_left (not_le.mpr hl)
  have hm := aligned_bound π a g T c _ _ hd he
  have hf := (mass_reindex (order I) idx (ind (rangeSlots π a g T c))).le.trans hm
  have h := extraction B _ _ σ (order I) (order_lo I) (order_hi I)
    (represents_slots (T := T) idx hc hs) hf
  unfold rate at h
  rw [Fintype.card_coe, show Fintype.card (Cube (Fin n ⊕ Fin d)) = Fintype.card (G → A)
    from by simp [Cube,hsize]] at h
  exact h

theorem four_loss (d : ℕ) : correctionLoss (Fin 2) d =
    (2:ℝ) ^ (-1 - (13:ℝ)*d/20) := by
  have e : order (Fin 2) = 20/13 := by simp [order,exponent]
  rw [correctionLoss,e, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -1 - (13:ℝ)*d/20 = -(d:ℝ)*(1/(20/13)) - 1 by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]

end QromOT.BatchOT.Grouped.Walsh
