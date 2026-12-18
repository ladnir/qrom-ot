import QromOT.Grouped.Walsh

/-! # The rank bound implies a bound on each nonzero dual frequency -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


open Function Module OutputMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tr (B : Cube I →ₗ[ZMod 2] Cube J) (w : Cube J) : Cube I :=
  (dotProductEquiv (ZMod 2) I).symm ((dotProductEquiv (ZMod 2) J w).comp B)

theorem dot_tr (B : Cube I →ₗ[ZMod 2] Cube J) (w : Cube J) (x : Cube I) :
    tr B w ⬝ᵥ x = w ⬝ᵥ B x := by
  change dotProductEquiv (ZMod 2) I (tr B w) x = _
  rw [tr, LinearEquiv.apply_symm_apply]
  rfl

theorem tr_inj (B : Cube I →ₗ[ZMod 2] Cube J) (hB : Surjective B) :
    Injective (tr B) := by
  intro a b h
  apply (dotProductEquiv (ZMod 2) J).injective
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hB x
  change a ⬝ᵥ B y = b ⬝ᵥ B y
  rw [← dot_tr,← dot_tr,h]

theorem tr_ne (B : Cube I →ₗ[ZMod 2] Cube J) (hB : Surjective B) {w : Cube J}
    (hw : w ≠ 0) : tr B w ≠ 0 := by
  obtain ⟨v,hv⟩ := witness hw
  obtain ⟨x,rfl⟩ := hB v
  rw [← dot_tr] at hv
  intro e
  simp [e] at hv

variable {n d : ℕ} {U : Type} [Fintype U] (B : OutputFamily n d U)

def imageSet (u : U) : Finset (Raw n d) :=
  (univ.erase 0).image (tr (B.map u))

theorem dual_rank (v : Raw n d) :
    (univ.filter fun u => v ∈ imageSet B u).card * 2^d ≤ Fintype.card U := by
  by_cases hv : v = 0
  · subst v
    have e (u) : 0 ∉ imageSet B u := by
      intro h
      obtain ⟨w,hw,he⟩ := mem_image.mp h
      exact tr_ne _ (B.onto u) (mem_erase.mp hw).1 he
    simp [e]
  let L := dotProductEquiv (ZMod 2) (Fin n ⊕ Fin d) v
  let K := LinearMap.ker L
  have hL : Surjective L := by
    obtain ⟨x,hx⟩ := witness hv
    intro a
    exact ⟨a • x, by rw [map_smul, show L x = 1 from hx,smul_eq_mul,mul_one]⟩
  have hd : finrank (ZMod 2) K + 1 = n+d := by
    have e := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_self,
      finrank_fintype_fun_eq_card, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm] at e
    exact e
  have hsub : (univ.filter fun u => v ∈ imageSet B u) ⊆
      (univ.filter fun u => ¬Surjective ((B.map u).domRestrict K)) := by
    intro u hu
    obtain ⟨w,hw,he⟩ := mem_image.mp (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _,fun hs => ?_⟩
    obtain ⟨y,hy⟩ := witness (mem_erase.mp hw).1
    obtain ⟨x,rfl⟩ := hs y
    change w ⬝ᵥ B.map u x.val = 1 at hy
    rw [← dot_tr, he, show v ⬝ᵥ x.val = 0 from x.property] at hy
    exact zero_ne_one hy
  refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans ?_
  have h := B.rank K hd 0
  rw [← univ_product_univ,
    filter_product (fun b : Raw n d => b - 0 ∈ K)
      (fun u => ¬ Surjective ((B.map u).domRestrict K)), card_product,
    show (2:ℕ)^1 - 1 = 1 by decide,one_mul] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (2:ℕ)^(n+d) by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [← card_passing K hd 0]
  ring

end QromOT.BatchOT.Grouped.Walsh
