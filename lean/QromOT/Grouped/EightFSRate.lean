import QromOT.Grouped.EightVerifyBound

/-! # Counting failures of the check on eight arbitrary decoded branches -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Finset CorruptSender.Proofs Protocol
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1600000

structure CheckSpec (S : Suite) (k m : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [dec : DecidableEq F]
  [algebra : Algebra Bit F]
  pack : (S.G × Index → Bit) →ₗ[Bit] (Fin k → F)
  pack_inj : Function.Injective pack
  points : Fin m → F
  points_injective : Function.Injective points
  checkEquiv : S.J ≃ Fin m
  checkWords : S.CheckCoins ≃ (Fin m → F)
  column_pack : ∀ w j, S.columns w j = Separation.col pack points (checkWords w) (checkEquiv j)

attribute [instance] CheckSpec.field CheckSpec.finite CheckSpec.dec CheckSpec.algebra
variable {S : Suite} {k m : ℕ} (D : CheckSpec S k m)

theorem collision_count (v : Pattern S) :
    (univ.filter fun γ : LinearMap.ker S.π => ∃ i, ¬ Function.Injective
      (adjusted v (γ : Seed) i)).card ≤ Fintype.card S.G * Nat.choose (2 ^ Fintype.card Index) 2 := by
  have hh := tweak_bound (G := S.G) (I := Index)
    (fun γ : LinearMap.ker S.π => (γ : Seed)) Subtype.val_injective v.2
  refine le_trans (le_of_eq ?_) hh
  apply congrArg Finset.card
  congr 1

include D in
theorem ratio (den num : ℕ)
    (tweakRoom : den * (Fintype.card S.G * Nat.choose (2 ^ Fintype.card Index) 2) ≤
      num * Fintype.card (LinearMap.ker S.π))
    (checkRoom : den * (Nat.choose (Fintype.card (S.G → Digit)) 2 *
      7^(m - 2*(k-1))) ≤ 8^(m - 2*(k-1))) (v : Pattern S) :
    den * (univ.filter (badSlice v)).card ≤ (num+1) * Fintype.card (CheckSlice S) := by
  let NativeTags := S.J → ZMod 2 → Seed → ZMod 2
  let TagRest := {η : Salt // η ≠ v.1} → NativeTags
  let Coins := Separation.Coins D.F Seed m
  let Adjusted := LinearMap.ker S.π × Coins
  let tagEquiv : NativeTags ≃ (Fin m → ZMod 2 → Seed → ZMod 2) :=
    D.checkEquiv.arrowCongr (Equiv.refl _)
  let move : {x : Seed // S.π x = 0} × S.CheckCoins × (NativeTags × TagRest) ≃
      ({x : Seed // S.π x = 0} × S.CheckCoins × NativeTags) × TagRest :=
    { toFun := fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2)
      invFun := fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let split : CheckSlice S ≃ Adjusted × TagRest :=
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.funSplitAt v.1 NativeTags))).trans
      move).trans (((Equiv.refl (LinearMap.ker S.π)).prodCongr (D.checkWords.prodCongr tagEquiv)).prodCongr (Equiv.refl _))
  let c (γ : LinearMap.ker S.π) := adjusted v (γ : Seed)
  let Z (γ : LinearMap.ker S.π) := ∃ i, ¬ Function.Injective (c γ i)
  let B (γ : LinearMap.ker S.π) (w : Coins) := ¬ Separates S.π
    (Separation.col (D.pack) D.points w.1) w.2 (selected (c γ))
  have hz : den * (univ.filter Z).card ≤ num * Fintype.card (LinearMap.ker S.π) :=
    (Nat.mul_le_mul_left _ (collision_count v)).trans tweakRoom
  have hb (γ) : den * (univ.filter (B γ)).card ≤ Fintype.card Coins := by
    have h := separation_bound S.π (D.pack) D.points (D.pack_inj)
      D.points_injective (selected (c γ))
    rw [← mul_assoc] at h
    exact FS.rescale (by positivity) h checkRoom
  let event (w : Adjusted) := Z w.1 ∨ B w.1 w.2
  have hcount : den * (univ.filter event).card ≤ (num+1) * Fintype.card Adjusted := by
    exact FS.orSlice Z B den num hz hb
  have hdesc (w : CheckSlice S) : badSlice v w ↔ event (split w).1 := by
    change badSlice v w ↔ Z ((Equiv.refl (LinearMap.ker S.π)) w.1) ∨
      B ((Equiv.refl (LinearMap.ker S.π)) w.1) (D.checkWords w.2.1, tagEquiv (w.2.2 v.1))
    unfold badSlice

    refine or_congr Iff.rfl (not_congr ?_)
    have hcol := funext (D.column_pack w.2.1)
    have htag : w.2.2 v.1 = fun j => tagEquiv (w.2.2 v.1) (D.checkEquiv j) := by
      funext j
      change w.2.2 v.1 j = w.2.2 v.1 (D.checkEquiv.symm (D.checkEquiv j))
      rw [Equiv.symm_apply_apply]
    conv_lhs => rw [hcol, htag]
    unfold Separates
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      separated_reindex ..
  have h := FS.marginalCount split event (badSlice v) hdesc den (num+1) (by
    rw [mul_comm]
    exact hcount)
  rwa [mul_comm] at h

include D in
theorem rate (sec : ℕ)
    (tweakRoom : 2^(sec+5) * (Fintype.card S.G * Nat.choose (2 ^ Fintype.card Index) 2) ≤
      Fintype.card (LinearMap.ker S.π))
    (checkRoom : 2^(sec+5) * (Nat.choose (Fintype.card (S.G → Digit)) 2 *
      7^(m - 2*(k-1))) ≤ 8^(m - 2*(k-1))) (v : Pattern S) :
    2^(sec+4) * (univ.filter (badSlice v)).card ≤ Fintype.card (CheckSlice S) := by
  have h := ratio D (2^(sec+5)) 1 (by rwa [one_mul]) checkRoom v
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc, ← pow_succ']
  exact h

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
