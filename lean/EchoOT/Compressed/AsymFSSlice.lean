module

public import EchoOT.Compressed.AsymFSSchedule
public import EchoOT.BatchOT.AdaptiveFSProfiles
import all EchoOT.BatchOT.AdaptiveFSCount

/-! # Counting the protocol's ordinary check and tweak bad events -/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.General.Realization.AsymFS
open Finset CorruptSender CorruptSender.Proofs
open scoped Classical

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- The packet salt and the two label vectors before the common tweak. -/
abbrev Shape (P : Params) := P.Salt × (P.Row → P.L) × (P.Row → P.L)

/-- The logarithm of the number of shapes is bounded by the salt width and two
labels per raw row. -/
theorem shapeRoomOfBits {P : Params} (saltBits labelBits : ℕ)
    (hsalt : Fintype.card P.Salt ≤ 2^saltBits) (hlabel : Fintype.card P.L ≤ 2^labelBits) :
    Fintype.card (Shape P) ≤ 2^(saltBits + 2*Fintype.card P.Row*labelBits) := by
  simp only [Shape, Fintype.card_prod, Fintype.card_fun]
  calc
    _ ≤ 2^saltBits * ((2^labelBits)^Fintype.card P.Row * (2^labelBits)^Fintype.card P.Row) :=
      Nat.mul_le_mul hsalt (Nat.mul_le_mul (Nat.pow_le_pow_left hlabel _) (Nat.pow_le_pow_left hlabel _))
    _ = _ := by
      simp_rw [← pow_mul, ← pow_add]
      congr 1
      ring

abbrev Slice (P : Params) :=
  P.TweakVal × P.CheckVal × (P.Salt → P.Check → ZMod 2 → P.L → ZMod 2)

/-- The protocol's structural bad event on one check and tweak slice. -/
def badSlice (P : Params) (v : Shape P) (ω : Slice P) : Prop :=
  let D := fun i => v.2.2 i + P.tweak ω.1
  (∃ i, D i = 0) ∨ ∃ b b', NeedsSeparation P.π D b b' ∧
    ¬ Separated P.π (P.column ω.2.1) (ω.2.2 v.1) v.2.1 D b b'

/-- Uniform tweaks and independently sampled check words and tags give the slice
count at the rate required by the dyadic schedule. The hypotheses compare the
tweak space and grid parameters to the row count. -/
theorem sliceRateOfSound {P : Params} (S : P.Sound) (sec : ℕ)
    (tweakRoom : 2^(sec+5) * Fintype.card P.Row ≤ Fintype.card (LinearMap.ker P.π))
    (checkRoom : 2^(sec+5) * (Nat.choose (2 ^ Fintype.card P.Row) 2 *
      7^(S.m - 2*(S.k-1))) ≤ 8^(S.m - 2*(S.k-1))) (v : Shape P) :
    2^(sec+4) * (univ.filter (badSlice P v)).card ≤ Fintype.card (Slice P) := by
  classical
  let NativeTags := P.Check → ZMod 2 → P.L → ZMod 2
  let TagRest := {η : P.Salt // η ≠ v.1} → NativeTags
  let Coins := Separation.Coins S.F P.L S.m
  let Adjusted := LinearMap.ker P.π × Coins
  let tagEquiv : NativeTags ≃ (Fin S.m → ZMod 2 → P.L → ZMod 2) :=
    S.checkEquiv.arrowCongr (Equiv.refl _)
  let move : P.TweakVal × P.CheckVal × (NativeTags × TagRest) ≃
      (P.TweakVal × P.CheckVal × NativeTags) × TagRest :=
    { toFun := fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2)
      invFun := fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let split : Slice P ≃ Adjusted × TagRest :=
    (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.funSplitAt v.1 NativeTags))).trans
      move).trans ((S.tweakEquiv.prodCongr (S.checkWords.prodCongr tagEquiv)).prodCongr (Equiv.refl _))
  let D (γ : LinearMap.ker P.π) (i : P.Row) := v.2.2 i + (γ : P.L)
  let Z (γ : LinearMap.ker P.π) := ∃ i, D γ i = 0
  let B (γ : LinearMap.ker P.π) (w : Coins) :=
    ∃ b b', NeedsSeparation P.π (D γ) b b' ∧ ¬ Separated P.π
      (Separation.col S.pack S.points w.1) w.2 v.2.1 (D γ) b b'
  have hz : 2^(sec+5) * (univ.filter Z).card ≤ Fintype.card (LinearMap.ker P.π) := by
    have h := Separation.zero_difference P.π v.2.2
    exact (Nat.mul_le_mul_left _ (by simpa only [Z, D, FS.predCount] using h)).trans tweakRoom
  have hb (γ) : 2^(sec+5) * (univ.filter (B γ)).card ≤ Fintype.card Coins := by
    have h := Separation.all_pairs_separated P.π S.pack S.points v.2.1 (D γ)
      S.pack_injective S.points_injective
    have h' : (univ.filter (B γ)).card * 8^(S.m - 2*(S.k-1)) ≤
        (Nat.choose (2 ^ Fintype.card P.Row) 2 * 7^(S.m - 2*(S.k-1))) * Fintype.card Coins := by
      simpa only [B, Coins, FS.predCount, ← Nat.card_eq_fintype_card] using h
    exact FS.rescale (by positivity) h' checkRoom
  let event (w : Adjusted) := Z w.1 ∨ B w.1 w.2
  have hcount : 2^(sec+4) * (univ.filter event).card ≤ Fintype.card Adjusted := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc, ← pow_succ']
    have h := FS.orSlice Z B (2^(sec+5)) 1 (by rwa [one_mul]) hb
    simpa only [event, Adjusted, FS.predCount, ← Nat.card_eq_fintype_card] using h
  have hdesc (w : Slice P) : badSlice P v w ↔ event (split w).1 := by
    change (let d := fun i => v.2.2 i + P.tweak w.1
            (∃ i, d i = 0) ∨ ∃ b b', NeedsSeparation P.π d b b' ∧
              ¬ Separated P.π (P.column w.2.1) (w.2.2 v.1) v.2.1 d b b') ↔
      Z (S.tweakEquiv w.1) ∨ B (S.tweakEquiv w.1) (S.checkWords w.2.1, tagEquiv (w.2.2 v.1))
    rw [S.tweak_eq]
    dsimp only [Z, B, D, Prod.fst, Prod.snd]
    refine or_congr Iff.rfl (exists_congr fun b => exists_congr fun b' =>
      and_congr Iff.rfl (not_congr ?_))
    have hcol := funext (S.column_eq w.2.1)
    have htag : w.2.2 v.1 = fun j => tagEquiv (w.2.2 v.1) (S.checkEquiv j) := by
      funext j
      change w.2.2 v.1 j = w.2.2 v.1 (S.checkEquiv.symm (S.checkEquiv j))
      rw [Equiv.symm_apply_apply]
    conv_lhs => rw [hcol, htag]
    exact separated_reindex ..
  have h := FS.marginalCount split event (badSlice P v) hdesc (2^(sec+4)) 1 (by
    rw [one_mul, mul_comm]
    exact hcount)
  rwa [one_mul, mul_comm] at h

end EchoOT.BatchOT.General.Realization.AsymFS
