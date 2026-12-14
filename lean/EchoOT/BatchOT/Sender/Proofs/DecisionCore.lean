module

public import EchoOT.BatchOT.Sender.Steps
public import EchoOT.BatchOT.SenderExtract

/-!
# The combinatorial core of the decision step (step 7)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Proofs/Decision.lean` (see
`output/sender/vendored-s1f.md`), lines 35–325: `extractFacts`, `lam_add_smul`,
`findSome?_eq_of_unique`, the section `Core` (`passing_average`), and the simulator's view of the
honest receiver (`labelsAt_eq_eff`, `checkLab_eq`, `passes_iff`, `tagCond_iff`, `findClass_eq`).
The two back ends of the old games (`honest_eval`, `sim_eval`, `history`, which use
`Ideal.select`) and the client half (`Stage`, `Extraction.Client`) are dropped. The `open` of
`Extraction` is dropped (nothing kept uses it). Statements and proofs unchanged; this docstring
replaces the source's.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators

/-! ### The `SenderExtract` facts -/

/-- The two `SenderExtract` facts used by step 7. -/
theorem extractFacts : ExtractFacts := by
  refine ⟨?_, ?_⟩
  · intro L ι _ _ _ n π c0 D B bstar Dstar K _ hK hπ hsurj σ v
    have hsurj' : Function.Surjective ((SenderExtract.Bmap B).domRestrict K) := fun x => by
      obtain ⟨w, hw⟩ := hsurj x
      exact ⟨w, hw⟩
    exact SenderExtract.correction_uniform (c0 := c0) (bstar := bstar) π B hK hπ hsurj' σ v
  · intro L ι M _ _ _ _ n π c0 D B bstar Dstar K Hout Y hK hπ w hw σ j
    exact congrArg
      (fun x => Y j (σ j) + Hout j (σ j + (σ j + π (mix (B j) (eff c0 D (bstar + w))))) x)
      (SenderExtract.label_of_correction (c0 := c0) (bstar := bstar) π B hK hπ hw σ j)

/-! ### Small lemmas -/

/-- `lam` only depends on the pair `{z, z + Δ}`. -/
theorem lam_add_smul {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] (π : L →ₗ[ZMod 2] ZMod 2)
    {Δ : L} (hΔ : π Δ = 1) (v : ZMod 2) (z : L) (c : ZMod 2) :
    lam π Δ v (z + c • Δ) = lam π Δ v z := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp only [lam, one_smul, map_add, hΔ]
    rw [show v + (π z + 1) = (v + π z) + 1 by ring, add_smul, one_smul]
    calc z + Δ + ((v + π z) • Δ + Δ) = z + (v + π z) • Δ + (Δ + Δ) := by abel
      _ = z + (v + π z) • Δ := by rw [add_self_eq_zero_of_zmod2, add_zero]

/-- `findSome?` returns the common value when every hit has that value and there is a hit. -/
theorem findSome?_eq_of_unique {α β : Type*} (f : α → Option β) (d : β) :
    ∀ l : List α, (∀ x ∈ l, ∀ d', f x = some d' → d' = d) → (∃ x ∈ l, f x ≠ none) →
      l.findSome? f = some d
  | [], _, ⟨x, hx, _⟩ => by simp at hx
  | x :: l, h1, h2 => by
    rcases hfx : f x with _ | d'
    · simp only [List.findSome?_cons, hfx]
      refine findSome?_eq_of_unique f d l (fun x' hx' => h1 x' (List.mem_cons_of_mem _ hx')) ?_
      obtain ⟨x', hx', hne⟩ := h2
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact absurd hfx hne
      · exact ⟨x', hx', hne⟩
    · simp only [List.findSome?_cons, hfx]
      exact congrArg some (h1 x (by simp) d' hfx)

/-! ### The combinatorial core -/

section Core

variable {L ι J M Φ : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] {n : ℕ}
  (π : L →ₗ[ZMod 2] ZMod 2) (a : J → ι → ZMod 2) (g : J → ZMod 2 → L → ZMod 2)
  (T : J → ZMod 2 → ZMod 2) (c0 D : ι → L) (B : Fin n → ι → ZMod 2)

/-- **The per-history identity.** Off the statistical bad events, the sum over passing raw
choices of a continuation `F` of the honest correction and output equals the sum over passing
raw choices of the average over a uniform correction of `F` applied to the simulator's correction
and output, the simulator using the class `Dsel b` it finds from `b`. Rejecting choices
contribute the same constant `c` on both sides. -/
theorem passing_average
    (hD : ∀ i, D i ≠ 0) (hsep : ∀ b b', NeedsSeparation π D b b' → Separated π a g c0 D b b')
    (hrank : ∀ bstar, Passes π a g T c0 D bstar → ∀ v : Fin n → ZMod 2,
      ∃ w, Passes π a g T c0 D (bstar + w) ∧ (fun j => dot (B j) w) = v)
    (Dsel : (ι → ZMod 2) → L)
    (hDsel : ∀ b w i, Passes π a g T c0 D b → Passes π a g T c0 D (b + w) → w i ≠ 0 →
      Dsel b = D i)
    (p : (ι → ZMod 2) → Bool) (hp : ∀ b, p b = true ↔ Passes π a g T c0 D b)
    (Y : Φ → Fin n → ZMod 2 → M) (Hout : Φ → Fin n → ZMod 2 → L → M) (σ : Fin n → ZMod 2)
    (F : (Fin n → ZMod 2) → (Φ → Fin n → M) → ℝ) (c : ℝ) :
    ∑ b, (if p b = true then
        F (fun j => σ j + π (mix (B j) (eff c0 D b)))
          (fun φ j => Y φ j (σ j) + Hout φ j (σ j + (σ j + π (mix (B j) (eff c0 D b))))
            (mix (B j) (eff c0 D b)))
      else c) =
    ∑ b, (if p b = true then
        𝔼 u, F u (fun φ j => Y φ j (σ j) + Hout φ j (σ j + u j)
            (lam π (Dsel b) (σ j + u j) (mix (B j) (eff c0 D b))))
      else c) := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine sum_congr rfl fun b _ => ?_
    split_ifs
    · symm
      refine (Finset.expect_congr rfl fun u _ => ?_).trans (Finset.expect_const univ_nonempty _)
      congr 1
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    · rfl
  rw [sum_ite, sum_ite]
  congr 1
  by_cases hex : ∃ bstar, Passes π a g T c0 D bstar
  swap
  · simp only [not_exists] at hex
    have hemp : univ.filter (fun b => p b = true) = ∅ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, hp]
      exact hex b
    rw [hemp, sum_empty, sum_empty]
  obtain ⟨bstar, hb⟩ := hex
  obtain ⟨K, hKp, hKc⟩ := passing_affine hD hsep hb
  have hpK : ∀ b, p b = true ↔ b - bstar ∈ K := fun b => (hp b).trans (hKp b)
  have hshift : ∀ w, Passes π a g T c0 D (bstar + w) ↔ w ∈ K := fun w => by
    rw [hKp, add_sub_cancel_left]
  by_cases hK : K = ⊥
  · exfalso
    obtain ⟨w, hw, hBw⟩ := hrank bstar hb (fun _ => 1)
    have hwK := (hshift w).1 hw
    rw [hK, Submodule.mem_bot] at hwK
    subst hwK
    have := congrFun hBw ⟨0, Nat.pos_of_ne_zero hn⟩
    simp at this
  obtain ⟨Dstar, hπ, hmem⟩ := hKc hK
  have hKD : ∀ w ∈ K, ∀ i, w i ≠ 0 → D i = Dstar := fun w hw => ((hmem w).1 hw).1
  obtain ⟨w0, hw0K, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hw0
  have hDi0 : D i0 = Dstar := hKD w0 hw0K i0 hi0
  have hsel : ∀ b, Passes π a g T c0 D b → Dsel b = Dstar := by
    intro b hpb
    refine (hDsel b w0 i0 hpb ?_ hi0).trans hDi0
    rw [hKp]
    have := K.add_mem ((hKp b).1 hpb) hw0K
    rwa [sub_add_eq_add_sub] at this
  set ystar : Fin n → L := fun j => mix (B j) (eff c0 D bstar) with hystar
  set G : (Fin n → ZMod 2) → ℝ := fun u => F u (fun φ j => Y φ j (σ j) +
    Hout φ j (σ j + u j) (lam π Dstar (σ j + u j) (ystar j))) with hG
  have hL : ∀ b ∈ univ.filter (fun b => p b = true),
      F (fun j => σ j + π (mix (B j) (eff c0 D b)))
          (fun φ j => Y φ j (σ j) + Hout φ j (σ j + (σ j + π (mix (B j) (eff c0 D b))))
            (mix (B j) (eff c0 D b))) =
        G (fun j => σ j + π (mix (B j) (eff c0 D b))) := by
    intro b hb'
    have hpb := (hpK b).1 (mem_filter.1 hb').2
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ K, b = bstar + w := ⟨b - bstar, hpb, by abel⟩
    simp only [hG]
    congr 1
    funext φ j
    exact congrArg (fun x => Y φ j (σ j) + Hout φ j _ x)
      (SenderExtract.label_of_correction (c0 := c0) (bstar := bstar) π B hKD hπ hw σ j)
  have hR : ∀ b ∈ univ.filter (fun b => p b = true),
      (𝔼 u, F u (fun φ j => Y φ j (σ j) + Hout φ j (σ j + u j)
            (lam π (Dsel b) (σ j + u j) (mix (B j) (eff c0 D b))))) = 𝔼 u, G u := by
    intro b hb'
    have hpb := (hp b).1 (mem_filter.1 hb').2
    rw [hsel b hpb]
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ K, b = bstar + w := ⟨b - bstar, (hKp b).1 hpb, by abel⟩
    have hy : ∀ (t : ZMod 2) (j : Fin n),
        lam π Dstar t (mix (B j) (eff c0 D (bstar + w))) = lam π Dstar t (ystar j) := by
      intro t j
      rw [mix_eff_add_class (B j) c0 D bstar w (hKD w hw), lam_add_smul π hπ]
    simp only [hG, hy]
  rw [sum_congr rfl hL, sum_congr rfl hR]
  have : Fintype K := Fintype.ofFinite K
  have hre : ∀ f : (ι → ZMod 2) → ℝ,
      ∑ b ∈ univ.filter (fun b => p b = true), f b = ∑ w : K, f (bstar + w) := by
    intro f
    symm
    refine sum_bij' (fun w _ => bstar + (w : ι → ZMod 2))
      (fun b hb' => ⟨b - bstar, (hpK b).1 (mem_filter.1 hb').2⟩) ?_ ?_ ?_ ?_ ?_
    · intro w _
      simp only [mem_filter, mem_univ, true_and, hpK, add_sub_cancel_left]
      exact w.2
    · intro b _
      exact mem_univ _
    · intro w _
      ext1
      simp
    · intro b _
      simp
    · intro w _
      rfl
  rw [hre (fun b => G (fun j => σ j + π (mix (B j) (eff c0 D b)))), hre (fun _ => 𝔼 u, G u)]
  have hsurj : Function.Surjective ((SenderExtract.Bmap B).domRestrict K) := by
    intro v
    obtain ⟨w, hw, hBw⟩ := hrank bstar hb v
    exact ⟨⟨w, (hshift w).1 hw⟩, hBw⟩
  set U : K → Fin n → ZMod 2 := fun w j => σ j + π (mix (B j) (eff c0 D (bstar + w))) with hU
  have hcard : ∀ v, ((univ.filter fun w : K => U w = v).card : ℝ) =
      (Fintype.card K : ℝ) / 2 ^ n := by
    intro v
    have := SenderExtract.correction_uniform (c0 := c0) (bstar := bstar) π B hKD hπ hsurj σ v
    rw [eq_div_iff (by positivity)]
    exact_mod_cast this
  change ∑ w : K, G (U w) = _
  rw [← sum_fiberwise univ U (fun w => G (U w))]
  have h1 : ∀ v, ∑ w ∈ univ.filter (fun w => U w = v), G (U w) =
      ((Fintype.card K : ℝ) / 2 ^ n) * G v := by
    intro v
    rw [sum_congr rfl (fun w hw => congrArg G (mem_filter.1 hw).2), sum_const, nsmul_eq_mul,
      hcard]
  rw [sum_congr rfl fun v _ => h1 v, sum_const, card_univ, nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card, ← mul_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

end Core

/-! ### The simulator's view and the honest receiver -/

variable {P : Params}

theorem labelsAt_eq_eff (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet)
    (b : P.Row → ZMod 2) : labelsAt V k L b = eff (zeroLabel V k L) (diff V k L) b := by
  funext i
  simp only [labelsAt, eff, zeroLabel, diff]
  rcases zmod2_cases (b i) with h | h <;> rw [h] <;> simp

theorem checkLab_eq (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet)
    (b : P.Row → ZMod 2) (j : P.Check) :
    checkLab V k L b j = checkLabel (P.column V.checkVal) (zeroLabel V k L) (diff V k L) j b := by
  rw [checkLab, checkLabel, labelsAt_eq_eff]

theorem passes_iff (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (b : P.Row → ZMod 2) :
    passes V k f4 b = true ↔
      Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) b := by
  simp only [passes, decide_eq_true_eq, Passes, checkLab_eq]

theorem tagCond_iff (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (b : P.Row → ZMod 2) (Dc : P.L) (j : P.Check) :
    tagCond V k f4 b Dc j = true ↔
      f4.2 j (P.π (checkLabel (P.column V.checkVal) (zeroLabel V k f4.1) (diff V k f4.1) j b) + 1) =
        V.bit j (P.π (checkLabel (P.column V.checkVal) (zeroLabel V k f4.1) (diff V k f4.1) j b) + 1)
          (checkLabel (P.column V.checkVal) (zeroLabel V k f4.1) (diff V k f4.1) j b + Dc) := by
  simp only [tagCond, decide_eq_true_eq, checkLab_eq]

/-- **The class search is correct.** Off the zero-difference and separation events, for a
passing `b` with a nonzero passing shift `w`, `findClass` returns the difference of any row that
`w` touches: every row it may return carries a nonzero passing shift of its own class (solver
soundness, `PassingSet.class_test`), hence the same class (`PassingSet.same_class`); and the row
`i` itself is a hit (solver completeness, the list of rows is complete). -/
theorem findClass_eq (cfg : SimConfig P) (hrows : ∀ i, i ∈ cfg.rows)
    (hsolve : cfg.solve.Correct) (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f4 : P.Flight4) (hD : ∀ i, diff V k f4.1 i ≠ 0)
    (hsep : ∀ b b', NeedsSeparation P.π (diff V k f4.1) b b' →
      Separated P.π (P.column V.checkVal) V.bit (zeroLabel V k f4.1) (diff V k f4.1) b b')
    {b w : P.Row → ZMod 2} {i : P.Row}
    (hb : Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) b)
    (hw : Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1)
      (b + w))
    (hi : w i ≠ 0) :
    findClass cfg V k f4 b = some (diff V k f4.1 i) := by
  have hcls : ∀ i', w i' ≠ 0 → diff V k f4.1 i' = diff V k f4.1 i := fun i' h =>
    (same_class hD hsep hb hw hw h hi).1
  have hodd : P.π (diff V k f4.1 i) = 1 := (same_class hD hsep hb hw hw hi hi).2
  unfold findClass
  apply findSome?_eq_of_unique
  · intro x _ d' hx
    simp only at hx
    split_ifs at hx with hc
    obtain ⟨hπx, hsome⟩ := hc
    cases hx
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hw'0, hmask, heqs⟩ := (hsolve _ _ _).1 w' hw'
    have hw'cls : ∀ i', w' i' ≠ 0 → diff V k f4.1 i' = diff V k f4.1 x := by
      intro i' h
      by_contra hne
      exact h (hmask i' (by simpa using hne))
    have hpass : Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1)
        (diff V k f4.1) (b + w') := by
      refine (class_test P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1)
        (diff V k f4.1) hπx hw'cls hb).2 fun j hj => ?_
      by_contra hne
      have ht : tagCond V k f4 b (diff V k f4.1 x) j = false :=
        Bool.eq_false_iff.2 fun h => hne ((tagCond_iff V k f4 b _ j).1 h)
      have h0 := heqs j (by simp [ht])
      rw [h0] at hj
      exact absurd hj (by decide)
    obtain ⟨i', hi'⟩ := Function.ne_iff.mp hw'0
    exact (hw'cls i' hi').symm.trans (same_class hD hsep hb hpass hw hi' hi).1
  · refine ⟨i, hrows i, ?_⟩
    simp only
    rw [ite_eq_left]
    · simp
    refine ⟨hodd, ?_⟩
    by_contra hnone
    have hnone' : cfg.solve (P.column V.checkVal) (fun i' => decide (diff V k f4.1 i' =
        diff V k f4.1 i)) (fun j => !tagCond V k f4 b (diff V k f4.1 i) j) = none := by
      simpa using hnone
    have h0 := (hsolve _ _ _).2 hnone' w ?_ ?_
    · exact hi (congrFun h0 i)
    · intro i' h
      by_contra hne
      simp [hcls i' hne] at h
    · intro j hj
      rcases zmod2_cases (dot (P.column V.checkVal j) w) with h0 | h1
      · exact h0
      have := (class_test P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1)
        (diff V k f4.1) hodd hcls hb).1 hw j h1
      have ht := (tagCond_iff V k f4 b (diff V k f4.1 i) j).2 this
      simp [ht] at hj

end EchoOT.BatchOT.CorruptSender.Proofs
