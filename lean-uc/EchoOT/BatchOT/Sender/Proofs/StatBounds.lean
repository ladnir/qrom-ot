module

public import EchoOT.BatchOT.Sender.Steps
public import EchoOT.BatchOT.Instance

/-!
# The three bounds of the statistical step of the corrupt-sender proof

For every `P` with `S : Params.Sound P` this file proves the three hypotheses of the statistical
step `Step6` with explicit constants:

* `zeroBound`: `ZeroBound P (|Row| / |ker π|)`, from `Separation.zero_difference`, since a uniform
  tweak expansion value gives a uniform tweak on `ker π` (`Params.Sound.tweakEquiv`);
* `sepBound`: `SepBound P (C(2^|Row|, 2) · 7^(m - 2(k-1)) / 8^(m - 2(k-1)))`, from
  `Separation.all_pairs_separated`, since a uniform check expansion value gives uniform
  multipliers (`Params.Sound.checkWords`, `Params.Sound.column_eq`) and the tag oracle is a
  uniform function on the checks, reindexed by `Params.Sound.checkEquiv`;
* `rankBound`: `RankBound P (1 / 2^s)`, from `PassingSet.passing_affine` and
  `OutputMap.rank_loss`, through the split `Row ≃ Fin n ⊕ Fin s` and `Params.Sound.outRow_eq`.

In `rankBound` the event `RankFail` depends only on the passing set, which `passing_affine`
fixes as an affine set `bstar + K` before `b` and `ab` are drawn; `b` enters only through
`Passes b`, i.e. `b - bstar ∈ K`.

At the concrete instance (`Instance.batch169`, `Instance.batch169Sound`) the three constants are
`169 / 2²⁷¹`, `C(2¹⁶⁹, 2) · 7¹⁹⁸⁵ / 8¹⁹⁸⁵` and `2⁻⁴¹`, and they add up to `Profile.dAff`
(`statBounds_batch169`).
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators

/-! ### Averages of indicators -/

/-- An average of an indicator is at most `c` when the event has at most `c · |X|` points. -/
theorem expect_indicator_le {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] {c : ℝ}
    (hc : 0 ≤ c) (h : ((univ.filter p).card : ℝ) ≤ c * Fintype.card X) :
    (𝔼 x, if p x then (1 : ℝ) else 0) ≤ c := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    exact h

/-- Two nested averages of an indicator, as a count on the product. -/
theorem expect_expect_indicator_le {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → Prop)
    [∀ x y, Decidable (p x y)] {c : ℝ} (hc : 0 ≤ c)
    (h : ((univ.filter fun t : X × Y => p t.1 t.2).card : ℝ) ≤
      c * (Fintype.card X * Fintype.card Y)) :
    (𝔼 x, 𝔼 y, if p x y then (1 : ℝ) else 0) ≤ c := by
  rw [← Finset.expect_product' univ univ (fun x y => if p x y then (1 : ℝ) else 0),
    Finset.univ_product_univ]
  refine expect_indicator_le (fun t : X × Y => p t.1 t.2) hc ?_
  rwa [Fintype.card_prod, Nat.cast_mul]

theorem ite_one_zero_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> norm_num

/-- Transport of an indicator average along a bijection, with an implication of events. -/
theorem expect_ite_equiv_le {X X' : Type*} [Fintype X] [Fintype X'] (e : X ≃ X')
    (p : X → Prop) (q : X' → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q (e x)) :
    (𝔼 x, if p x then (1 : ℝ) else 0) ≤ 𝔼 x', if q x' then (1 : ℝ) else 0 := by
  calc (𝔼 x, if p x then (1 : ℝ) else 0) ≤ 𝔼 x, if q (e x) then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun x _ => ite_one_zero_le (h x)
    _ = _ := Fintype.expect_equiv e _ _ fun _ => rfl

/-- Transport of a double indicator average along two bijections. -/
theorem expect_expect_ite_equiv_le {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X']
    [Fintype Y'] (e₁ : X ≃ X') (e₂ : Y ≃ Y') (p : X → Y → Prop) (q : X' → Y' → Prop)
    [∀ x y, Decidable (p x y)] [∀ x y, Decidable (q x y)]
    (h : ∀ x y, p x y → q (e₁ x) (e₂ y)) :
    (𝔼 x, 𝔼 y, if p x y then (1 : ℝ) else 0) ≤ 𝔼 x', 𝔼 y', if q x' y' then (1 : ℝ) else 0 := by
  calc (𝔼 x, 𝔼 y, if p x y then (1 : ℝ) else 0)
        ≤ 𝔼 x, 𝔼 y', if q (e₁ x) y' then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun x _ => expect_ite_equiv_le e₂ _ _ (h x)
    _ = _ := Fintype.expect_equiv e₁ _ _ fun _ => rfl

variable {P : Params}

/-! ### The zero-difference bound -/

/-- (`ZeroBound`) A uniform tweak makes some difference vanish with probability at most
`|Row| / |ker π|` (profile: `169 / 2²⁷¹`). -/
theorem zeroBound (S : P.Sound) :
    ZeroBound P ((Fintype.card P.Row : ℝ) / Nat.card (LinearMap.ker P.π)) := by
  classical
  intro D0
  have hpos : (0 : ℝ) < Nat.card (LinearMap.ker P.π) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos
  refine (expect_ite_equiv_le S.tweakEquiv _
    (fun Γ : LinearMap.ker P.π => ∃ i, D0 i + (Γ : P.L) = 0) fun tv h => ?_).trans ?_
  · rwa [← S.tweak_eq]
  · refine expect_indicator_le _ (by positivity) ?_
    simp only [Nat.card_eq_fintype_card] at hpos ⊢
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast Separation.zero_difference P.π D0

/-! ### The separation bound -/

/-- Separation does not depend on the indexing of the checks. -/
theorem separated_reindex {L ι J J' : Type*} [AddCommGroup L] [Module (ZMod 2) L] [Fintype ι]
    (π : L →ₗ[ZMod 2] ZMod 2) (e : J ≃ J') (a : J' → ι → ZMod 2)
    (g : J' → ZMod 2 → L → ZMod 2) (c0 D : ι → L) (b b' : ι → ZMod 2) :
    Separated π (fun j => a (e j)) (fun j => g (e j)) c0 D b b' ↔ Separated π a g c0 D b b' := by
  constructor
  · rintro ⟨j, h⟩
    exact ⟨e j, h⟩
  · rintro ⟨j', h⟩
    obtain ⟨j, rfl⟩ := e.surjective j'
    exact ⟨j, h⟩

/-- (`SepBound`) Uniform check expansion values and tag oracles leave some pair that needs
separation unseparated with probability at most `C(2^|Row|, 2) · (7/8)^(m - 2(k-1))`
(profile: `C(2¹⁶⁹, 2) (7/8)¹⁹⁸⁵`). -/
theorem sepBound (S : P.Sound) :
    SepBound P ((Nat.choose (2 ^ Fintype.card P.Row) 2 : ℝ) * 7 ^ (S.m - 2 * (S.k - 1)) /
      8 ^ (S.m - 2 * (S.k - 1))) := by
  classical
  intro c0 D
  let e₂ : (P.Check → ZMod 2 → P.L → ZMod 2) ≃ (Fin S.m → ZMod 2 → P.L → ZMod 2) :=
    S.checkEquiv.arrowCongr (Equiv.refl _)
  have he₂ : ∀ g j, e₂ g (S.checkEquiv j) = g j := fun g j => by
    simp [e₂, Equiv.arrowCongr_apply]
  refine (expect_expect_ite_equiv_le S.checkWords e₂ _
    (fun (β : Fin S.m → S.F) (g' : Fin S.m → ZMod 2 → P.L → ZMod 2) =>
      ∃ b b', NeedsSeparation P.π D b b' ∧
        ¬ Separated P.π (Separation.col S.pack S.points β) g' c0 D b b')
    fun cv g h => ?_).trans ?_
  · obtain ⟨b, b', hn, hs⟩ := h
    refine ⟨b, b', hn, fun hs' => hs ?_⟩
    have hcol : P.column cv =
        fun j => Separation.col S.pack S.points (S.checkWords cv) (S.checkEquiv j) :=
      funext (S.column_eq cv)
    have hg : g = fun j => e₂ g (S.checkEquiv j) := funext fun j => (he₂ g j).symm
    rw [hcol, hg, separated_reindex]
    exact hs'
  · refine expect_expect_indicator_le _ (by positivity) ?_
    have h := Separation.all_pairs_separated P.π S.pack S.points c0 D S.pack_injective
      S.points_injective
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    convert h' using 2
    simp [Separation.Coins, Fintype.card_prod]

/-! ### The rank bound -/

/-- The rows of `B` as binary vectors over the raw rows. -/
theorem dot_outRow (S : P.Sound) (ab : P.OutSeed) (j : Fin P.n) (w : P.Row → ZMod 2) :
    dot (P.outRow ab j) w =
      OutputMap.B S.blk S.proj (S.outSeedEquiv ab).1 (S.outSeedEquiv ab).2
        (w ∘ S.rowSplit.symm) j := by
  have hw : w ∘ S.rowSplit.symm =
      ∑ i, w i • (Pi.single (S.rowSplit i) 1 : Fin P.n ⊕ Fin S.s → ZMod 2) := by
    ext x
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (S.rowSplit.symm x)]
    · simp
    · intro i _ hi
      rw [ite_eq_right_iff]
      intro h
      exact absurd (by rw [h, Equiv.symm_apply_apply]) hi
    · simp
  rw [hw, map_sum, Finset.sum_apply, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, S.outRow_eq, mul_comm]

/-- (`RankBound`) When no difference is zero and every pair that needs separation is separated,
a uniform raw choice passes and a uniform output-map seed leaves the passing directions not
mapped onto `𝔽₂ⁿ` with joint probability at most `2⁻ˢ` (profile: `2⁻⁴¹`). -/
theorem rankBound (S : P.Sound) : RankBound P (1 / 2 ^ S.s) := by
  classical
  intro c0 D a g tags hD hsep
  by_cases hex : ∃ bstar, Passes P.π a g tags c0 D bstar
  swap
  · refine (expect_expect_ite_equiv_le (Equiv.refl _) (Equiv.refl _) _
      (fun (_ : P.Row → ZMod 2) (_ : P.OutSeed) => False) fun b _ h => hex ⟨b, h.1⟩).trans ?_
    simp
  obtain ⟨bstar, hb⟩ := hex
  obtain ⟨K, hK, -⟩ := passing_affine hD hsep hb
  let e : (P.Row → ZMod 2) ≃ₗ[ZMod 2] (Fin P.n ⊕ Fin S.s → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) S.rowSplit.symm
  have he : ∀ w, e w = w ∘ S.rowSplit.symm := fun w => rfl
  let K' := K.map (e : (P.Row → ZMod 2) →ₗ[ZMod 2] (Fin P.n ⊕ Fin S.s → ZMod 2))
  refine (expect_expect_ite_equiv_le e.toEquiv S.outSeedEquiv _
    (fun (x : Fin P.n ⊕ Fin S.s → ZMod 2) (p : S.E × S.E) => x - e bstar ∈ K' ∧
      ¬ Function.Surjective ((OutputMap.B S.blk S.proj p.1 p.2).domRestrict K'))
    fun b ab h => ?_).trans ?_
  · obtain ⟨hpb, b', hb', v, hv⟩ := h
    refine ⟨?_, fun hsurj => ?_⟩
    · show e b - e bstar ∈ K'
      rw [← map_sub]
      exact Submodule.mem_map_of_mem ((hK b).1 hpb)
    · obtain ⟨⟨x, hx⟩, hxv⟩ := hsurj v
      obtain ⟨w, hwK, rfl⟩ := Submodule.mem_map.1 hx
      have hpass : Passes P.π a g tags c0 D (b' + w) := by
        rw [hK]
        have := add_mem ((hK b').1 hb') hwK
        convert this using 1
        abel
      apply hv w hpass
      rw [← hxv]
      funext j
      rw [dot_outRow S]
      rfl
  · refine expect_expect_indicator_le _ (by positivity) ?_
    obtain ⟨d, hd⟩ : ∃ d, Module.finrank (ZMod 2) K' + d = P.n + S.s := by
      refine ⟨P.n + S.s - Module.finrank (ZMod 2) K', ?_⟩
      have := Submodule.finrank_le K'
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin] at this
      omega
    have h := OutputMap.rank_loss S.blk S.proj S.blk_injective S.proj_surjective K' hd (e bstar)
    set c := (univ.filter fun t : (Fin P.n ⊕ Fin S.s → ZMod 2) × S.E × S.E =>
      t.1 - e bstar ∈ K' ∧
        ¬ Function.Surjective ((OutputMap.B S.blk S.proj t.2.1 t.2.2).domRestrict K')).card
      with hc
    have hcnt : c * 2 ^ S.s ≤ 2 ^ (P.n + S.s) * Fintype.card S.E ^ 2 := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos d)
      calc 2 ^ d * (c * 2 ^ S.s) = c * 2 ^ d * 2 ^ S.s := by ring
        _ ≤ (2 ^ d - 1) * 2 ^ (P.n + S.s) * Fintype.card S.E ^ 2 := h
        _ ≤ 2 ^ d * (2 ^ (P.n + S.s) * Fintype.card S.E ^ 2) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have hX : Fintype.card (Fin P.n ⊕ Fin S.s → ZMod 2) = 2 ^ (P.n + S.s) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hcnt' : (c : ℝ) * 2 ^ S.s ≤ 2 ^ (P.n + S.s) * (Fintype.card S.E : ℝ) ^ 2 := by
      exact_mod_cast hcnt
    rw [hX, Fintype.card_prod, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [hcnt']

/-! ### The constants at `batch169` -/

section Batch169

open Instance

variable (decFail : ℝ) (hdec : DecBound decFail)

/-- The zero-difference constant of `zeroBound` at `batch169` is `169 / 2²⁷¹`. -/
theorem zeroConst_batch169 :
    (Fintype.card batch169.Row : ℝ) / Nat.card (LinearMap.ker batch169.π) = 169 / 2 ^ 271 := by
  rw [card_row, card_ker, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

/-- The separation constant of `sepBound` at `batch169` is `C(2¹⁶⁹, 2) · 7¹⁹⁸⁵ / 8¹⁹⁸⁵`. -/
theorem sepConst_batch169 :
    (Nat.choose (2 ^ Fintype.card batch169.Row) 2 : ℝ) *
        7 ^ ((batch169Sound decFail hdec).m - 2 * ((batch169Sound decFail hdec).k - 1)) /
        8 ^ ((batch169Sound decFail hdec).m - 2 * ((batch169Sound decFail hdec).k - 1)) =
      (Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985 := by
  have hm : (batch169Sound decFail hdec).m - 2 * ((batch169Sound decFail hdec).k - 1) = 1985 :=
    rfl
  rw [card_row, hm]

/-- The rank constant of `rankBound` at `batch169` is `2⁻⁴¹`. -/
theorem rankConst_batch169 : (1 : ℝ) / 2 ^ (batch169Sound decFail hdec).s = 1 / 2 ^ 41 := rfl

/-- The three constants at `batch169` add up to `Profile.dAff`. -/
theorem statConst_batch169 :
    (169 / 2 ^ 271 + (Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985 + 1 / 2 ^ 41 : ℝ) =
      (Profile.dAff : ℝ) := by
  rw [Profile.dAff]
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

/-- The three hypotheses of the statistical step at `batch169`, with `pz = 169 / 2²⁷¹`,
`ps = C(2¹⁶⁹, 2) (7/8)¹⁹⁸⁵`, `pr = 2⁻⁴¹`, and `pz + ps + pr = d_aff`. -/
theorem statBounds_batch169 (decFail : ℝ) (hdec : DecBound decFail) :
    ZeroBound batch169 (169 / 2 ^ 271) ∧
      SepBound batch169 ((Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985) ∧
      RankBound batch169 (1 / 2 ^ 41) ∧
      (169 / 2 ^ 271 + (Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985 + 1 / 2 ^ 41 : ℝ) ≤
        (Profile.dAff : ℝ) := by
  refine ⟨?_, ?_, ?_, (statConst_batch169).le⟩
  · rw [← zeroConst_batch169]
    exact zeroBound (batch169Sound decFail hdec)
  · rw [← sepConst_batch169 decFail hdec]
    exact sepBound (batch169Sound decFail hdec)
  · rw [← rankConst_batch169 decFail hdec]
    exact rankBound (batch169Sound decFail hdec)

end Batch169

end EchoOT.BatchOT.CorruptSender.Proofs
