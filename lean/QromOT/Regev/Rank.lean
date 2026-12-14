module

public import QromOT.Algebra.Sender.Proofs.StatBounds

/-! # Systematic output maps from uniform binary tails -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.General.AsymRank

open Finset Function Module OutputMap
open scoped Classical BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Rows (n : ℕ) := Fin n → ZMod 2
abbrev Raw (n s : ℕ) := Fin n ⊕ Fin s → ZMod 2
abbrev Tail (n s : ℕ) := Rows n →ₗ[ZMod 2] Rows s

/-- The systematic output map is determined by the transpose of its random tail. -/
def systematic {n s : ℕ} (u : Tail n s) : Raw n s →ₗ[ZMod 2] Rows n where
  toFun x i := x (Sum.inl i) + ∑ j, u (Pi.single i 1) j * x (Sum.inr j)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem systematic_apply {n s : ℕ} (u : Tail n s) (x : Raw n s) (i : Fin n) :
    systematic u x i = x (Sum.inl i) + ∑ j, u (Pi.single i 1) j * x (Sum.inr j) :=
  rfl

private theorem dotSystematic {n s : ℕ} (u : Tail n s) (w : Rows n) (x : Raw n s) :
    w ⬝ᵥ systematic u x = (Sum.elim w (u w)) ⬝ᵥ x := by
  have hw : u w = ∑ i, w i • u (Pi.single i 1) := by
    have e : w = ∑ i, w i • (Pi.single i 1 : Rows n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    simp only [map_sum, map_smul]
  rw [dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [systematic_apply, Sum.elim_inl, Sum.elim_inr]
  rw [hw]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem systematic_onto {n s : ℕ} (u : Tail n s) : Surjective (systematic u) :=
  fun y => ⟨Sum.elim y 0, by ext i; simp [systematic_apply]⟩

/-- Each nonzero vector on the systematic coordinates gets a uniform
transpose-tail answer. The inequality also allows other seed distributions
represented by equally likely encodings. -/
def TailFibers {n s : ℕ} {Seed : Type} [Fintype Seed] (u : Seed → Tail n s) : Prop :=
  ∀ w : Rows n, w ≠ 0 → ∀ y : Rows s,
    (univ.filter fun a : Seed => u a w = y).card * 2^s ≤ Fintype.card Seed

private theorem cardFail {n s : ℕ} {Seed : Type} [Fintype Seed]
    (u : Seed → Tail n s) (hu : TailFibers u) (K : Submodule (ZMod 2) (Raw n s)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n+s) :
    (univ.filter fun a => ¬ Surjective ((systematic (u a)).domRestrict K)).card * 2^s ≤
      (2^d-1) * Fintype.card Seed := by
  classical
  let C := (univ.filter (· ∈ perp K)).erase 0
  have hC : C.card = 2^d-1 := by
    have hp := finrank_add_finrank_perp K
    simp only [Fintype.card_sum, Fintype.card_fin] at hp
    dsimp [C]
    rw [card_erase_of_mem (by simp), card_filter_mem]
    rw [Nat.add_left_cancel (hp.trans hd.symm)]
  let bad (c : Raw n s) := univ.filter fun a : Seed =>
    c ∘ Sum.inl ≠ 0 ∧ u a (c ∘ Sum.inl) = c ∘ Sum.inr
  have cover :
      (univ.filter fun a => ¬ Surjective ((systematic (u a)).domRestrict K)) ⊆ C.biUnion bad := by
    intro a ha
    have hbad := (mem_filter.mp ha).2
    have hproper : K.map (systematic (u a)) ≠ ⊤ := by
      rwa [← LinearMap.range_domRestrict, Ne, LinearMap.range_eq_top]
    obtain ⟨w, hw, hann⟩ := exists_ne_zero_dot_eq_zero _ hproper
    let c : Raw n s := Sum.elim w (u a w)
    have hl : c ∘ Sum.inl = w := rfl
    have hr : c ∘ Sum.inr = u a w := rfl
    refine mem_biUnion.mpr ⟨c, ?_, ?_⟩
    · have hc : c ≠ 0 := fun h => hw (hl.symm.trans (by rw [h]; rfl))
      refine mem_erase.mpr ⟨hc, mem_filter.mpr ⟨mem_univ _, (mem_perp K c).2 ?_⟩⟩
      intro x hx
      rw [show c ⬝ᵥ x = w ⬝ᵥ systematic (u a) x from (dotSystematic ..).symm]
      exact hann _ (Submodule.mem_map_of_mem hx)
    · exact mem_filter.mpr ⟨mem_univ _, by simpa only [hl, hr, and_true] using hw⟩
  have hfib (c : Raw n s) : (bad c).card * 2^s ≤ Fintype.card Seed := by
    by_cases hw : c ∘ Sum.inl = 0
    · simp [bad, hw]
    · apply le_trans _ (hu (c ∘ Sum.inl) hw (c ∘ Sum.inr))
      apply Nat.mul_le_mul_right
      exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩
  calc
    _ ≤ (C.biUnion bad).card * 2^s := Nat.mul_le_mul_right _ (card_le_card cover)
    _ ≤ (∑ c ∈ C, (bad c).card) * 2^s := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ c ∈ C, (bad c).card * 2^s := sum_mul ..
    _ ≤ ∑ _c ∈ C, Fintype.card Seed := sum_le_sum fun c _ => hfib c
    _ = _ := by rw [sum_const, hC, smul_eq_mul]

/-- A systematic map with bounded transpose-tail fibers satisfies the count
used by the protocol's private output-rank test. -/
def outputOfTail {n s : ℕ} {Seed : Type} [Fintype Seed]
    (u : Seed → Tail n s) (hu : TailFibers u) : OutputFamily n s Seed where
  map a := systematic (u a)
  onto a := by exact systematic_onto (u a)
  rank := fun K {d} hd x₀ => by
    rw [← univ_product_univ, filter_product (fun x : Raw n s => x - x₀ ∈ K)
      (fun a : Seed => ¬ Surjective ((systematic (u a)).domRestrict K)), card_product]
    calc
      _ = ((univ.filter fun x : Raw n s => x - x₀ ∈ K).card * 2^d) *
          ((univ.filter fun a : Seed => ¬ Surjective ((systematic (u a)).domRestrict K)).card * 2^s) := by
        ring
      _ = 2^(n+s) * ((univ.filter fun a : Seed =>
          ¬ Surjective ((systematic (u a)).domRestrict K)).card * 2^s) := by
        rw [card_passing K hd x₀]
      _ ≤ 2^(n+s) * ((2^d - 1) * Fintype.card Seed) := Nat.mul_le_mul_left _ (cardFail u hu K hd)
      _ = _ := by ring

/-- Uniformly sampled columns of the random tail. -/
abbrev MatrixSeed (n s : ℕ) := Fin s → Rows n

/-- Transpose action of the binary tail whose columns are supplied by the seed. -/
def matrixTail {n s : ℕ} (a : MatrixSeed n s) : Tail n s where
  toFun w j := w ⬝ᵥ a j
  map_add' w z := by ext j; simp [add_dotProduct]
  map_smul' c w := by ext j; simp [smul_dotProduct, smul_eq_mul]

private theorem matrixFibers {n s : ℕ} : TailFibers (matrixTail (n := n) (s := s)) := by
  intro w hw y
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have h1 : w i = 1 := (zmod2_cases (w i)).resolve_left hi
  let L : MatrixSeed n s →+ Rows s :=
    { toFun := fun a => matrixTail a w
      map_zero' := by ext j; simp [matrixTail]
      map_add' := by intro a b; ext j; simp [matrixTail, dotProduct_add] }
  have hL : Surjective L := by
    intro z
    refine ⟨fun j => Pi.single i (z j), ?_⟩
    funext j
    change w ⬝ᵥ Pi.single i (z j) = z j
    simp [dotProduct_single, h1]
  have hf := OutputMap.card_fiber_mul L hL y
  have hc : Fintype.card (Rows s) = 2^s := by simp [Rows]
  rw [hc] at hf
  exact hf.le

/-- A binary matrix with independent uniform entries gives a systematic output
family for every number of transfers and extra raw rows. -/
def uniformMatrix (n s : ℕ) : OutputFamily n s (MatrixSeed n s) :=
  outputOfTail matrixTail (by exact matrixFibers)

theorem tailFibersOfEquiv {n s : ℕ} {Seed Seed' : Type} [Fintype Seed] [Fintype Seed']
    (e : Seed ≃ Seed') (u : Seed' → Tail n s) (hu : TailFibers u) : TailFibers (u ∘ e) := by
  intro w hw y
  have hcard : (univ.filter fun a : Seed => (u ∘ e) a w = y).card =
      (univ.filter fun a : Seed' => u a w = y).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [hcard, Fintype.card_congr e]
  exact hu w hw y

/-- A bijective seed encoding preserves the uniform binary output family. -/
def uniformMatrixOfEquiv {n s : ℕ} {Seed : Type} [Fintype Seed]
    (e : Seed ≃ MatrixSeed n s) : OutputFamily n s Seed :=
  outputOfTail (matrixTail ∘ e) (by exact tailFibersOfEquiv e matrixTail matrixFibers)

open CorruptSender in
/-- The protocol's rank loss is at most 2^-sec whenever its sound output family
has at least sec extra raw rows. In particular the uniform binary family can
supply the output field of the soundness data. -/
theorem rankBoundAt {P : Params} (S : P.Sound) {sec : ℕ} (hs : sec ≤ S.s) :
    RankBound P (1 / (2 : ℝ)^sec) := by
  intro c D a g tags hD hsep
  refine (Proofs.rankBound S c D a g tags hD hsep).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hs)

end QromOT.BatchOT.General.AsymRank
