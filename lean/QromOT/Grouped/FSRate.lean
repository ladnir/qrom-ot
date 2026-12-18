module

public import QromOT.Grouped.Offers
public import QromOT.Regev.FSSlice

/-! # Counting bad Fiat–Shamir slices for grouped ciphertexts -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Finset CorruptSender.Proofs
open scoped Classical

variable {P : Params} (S : Shape P) (D : P.Sound)

/-- The adversary need not encode a common difference, even within one group. -/
abbrev Pattern := P.Salt × (S.G → S.A → S.I → P.L)
abbrev CheckSlice (P : Params) := General.Realization.AsymFS.Slice P

def pack : (S.G × S.I → ZMod 2) →ₗ[ZMod 2] (Fin D.k → D.F) :=
  D.pack.comp (show (S.G × S.I → ZMod 2) →ₗ[ZMod 2] (P.Row → ZMod 2) from
    { toFun := fun x => x ∘ S.coord.symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

theorem pack_inj : Function.Injective (S.pack D) := by
  intro x y e
  have h : x ∘ S.coord.symm = y ∘ S.coord.symm := D.pack_injective e
  exact funext fun i => by simpa using congrFun h (S.coord i)

theorem column_pack (w : P.CheckVal) (j : P.Check) :
    P.column w j ∘ S.coord =
      Separation.col (S.pack D) D.points (D.checkWords w) (D.checkEquiv j) := by
  funext i
  rw [D.column_eq]
  have eq : Pi.single i (1 : ZMod 2) ∘ S.coord.symm = Pi.single (S.coord i) 1 := by
    funext x
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  simp [Separation.col, pack, eq]

variable {S}
def adjusted (v : S.Pattern) (γ : P.L) (i : S.G) (a : S.A) (j : S.I) :=
  v.2 i a j + S.bits a j • γ

def badSlice (v : S.Pattern) (ω : CheckSlice P) : Prop :=
  let c := adjusted v (P.tweak ω.1)
  (∃ i, ¬ Function.Injective (c i)) ∨
    ¬ Separates P.π (fun j => P.column ω.2.1 j ∘ S.coord) (ω.2.2 v.1) (selected c)

theorem collision_count (v : S.Pattern) :
    (univ.filter fun γ : LinearMap.ker P.π => ∃ i, ¬ Function.Injective
      (adjusted v (γ : P.L) i)).card ≤
      Fintype.card S.G * Nat.choose (2 ^ Fintype.card S.I) 2 := by
  refine le_trans (card_le_card ?_) (tweak_bound
    (fun γ : LinearMap.ker P.π => (γ : P.L)) Subtype.val_injective
    (fun i a => v.2 i (S.bits.symm a)))
  intro γ h
  obtain ⟨i,hi⟩ := (mem_filter.mp h).2
  let : DecidableEq S.I := fun a b => Classical.propDecidable (a = b)
  let : DecidableEq P.L := fun a b => Classical.propDecidable (a = b)
  rw [Finset.mem_filter]
  refine ⟨mem_univ _,i,fun he => hi ?_⟩
  intro x y hxy
  apply S.bits.injective
  apply he
  funext j
  simp only [tweaked, Equiv.symm_apply_apply]
  exact congrFun hxy j


set_option maxHeartbeats 1000000 in
theorem rate (sec : ℕ)
    (tweakRoom : 2^(sec+5) * (Fintype.card S.G * Nat.choose (2 ^ Fintype.card S.I) 2) ≤
      Fintype.card (LinearMap.ker P.π))
    (checkRoom : 2^(sec+5) * (Nat.choose (Fintype.card (S.G → S.A)) 2 *
      7^(D.m - 2*(D.k-1))) ≤ 8^(D.m - 2*(D.k-1))) (v : S.Pattern) :
    2^(sec+4) * (univ.filter (badSlice v)).card ≤ Fintype.card (CheckSlice P) := by
  let NativeTags := P.Check → ZMod 2 → P.L → ZMod 2
  let TagRest := {η : P.Salt // η ≠ v.1} → NativeTags
  let Coins := Separation.Coins D.F P.L D.m
  let Adjusted := LinearMap.ker P.π × Coins
  let tagEquiv : NativeTags ≃ (Fin D.m → ZMod 2 → P.L → ZMod 2) :=
    D.checkEquiv.arrowCongr (Equiv.refl _)
  let move : P.TweakVal × P.CheckVal × (NativeTags × TagRest) ≃
      (P.TweakVal × P.CheckVal × NativeTags) × TagRest :=
    { toFun := fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2)
      invFun := fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let split : CheckSlice P ≃ Adjusted × TagRest :=
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.funSplitAt v.1 NativeTags))).trans
      move).trans ((D.tweakEquiv.prodCongr (D.checkWords.prodCongr tagEquiv)).prodCongr (Equiv.refl _))
  let c (γ : LinearMap.ker P.π) := adjusted v (γ : P.L)
  let Z (γ : LinearMap.ker P.π) := ∃ i, ¬ Function.Injective (c γ i)
  let B (γ : LinearMap.ker P.π) (w : Coins) := ¬ Separates P.π
    (Separation.col (S.pack D) D.points w.1) w.2 (selected (c γ))
  have hz : 2^(sec+5) * (univ.filter Z).card ≤ Fintype.card (LinearMap.ker P.π) :=
    (Nat.mul_le_mul_left _ (collision_count v)).trans tweakRoom
  have hb (γ) : 2^(sec+5) * (univ.filter (B γ)).card ≤ Fintype.card Coins := by
    have h := separation_bound P.π (S.pack D) D.points (S.pack_inj D)
      D.points_injective (selected (c γ))
    rw [← mul_assoc] at h
    exact FS.rescale (by positivity) h checkRoom
  let event (w : Adjusted) := Z w.1 ∨ B w.1 w.2
  have hcount : 2^(sec+4) * (univ.filter event).card ≤ Fintype.card Adjusted := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc, ← pow_succ']
    have h := FS.orSlice Z B (2^(sec+5)) 1 (by rwa [one_mul]) hb
    simpa only [event, Adjusted, FS.predCount, ← Nat.card_eq_fintype_card] using h
  have hdesc (w : CheckSlice P) : badSlice v w ↔ event (split w).1 := by
    change badSlice v w ↔ Z (D.tweakEquiv w.1) ∨
      B (D.tweakEquiv w.1) (D.checkWords w.2.1, tagEquiv (w.2.2 v.1))
    unfold badSlice
    rw [D.tweak_eq]
    refine or_congr Iff.rfl (not_congr ?_)
    have hcol := funext (S.column_pack D w.2.1)
    have htag : w.2.2 v.1 = fun j => tagEquiv (w.2.2 v.1) (D.checkEquiv j) := by
      funext j
      change w.2.2 v.1 j = w.2.2 v.1 (D.checkEquiv.symm (D.checkEquiv j))
      rw [Equiv.symm_apply_apply]
    conv_lhs => rw [hcol, htag]
    unfold Separates
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      separated_reindex ..
  have h := FS.marginalCount split event (badSlice v) hdesc (2^(sec+4)) 1 (by
    rw [one_mul, mul_comm]
    exact hcount)
  rwa [one_mul, mul_comm] at h

end QromOT.BatchOT.Grouped.Shape
