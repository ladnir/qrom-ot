module

public import QromOT.Concrete.Decoding.Moment
public import QromOT.Concrete.Decoding.Matching

/-!
# The decoding failure bound: the joint moment of two coordinates of `[mᵀv]`

Two coordinates `k ≠ l` of a negacyclic inner product `[mᵀv]` with `CBD₁` multipliers `m` and
i.i.d. inputs `v` share all their randomness. Written with the multiplier index outside,
coordinate `k` is `Σ_i Σ_j m_{i,j} · ±v_{i,k-j}`. Integrating out the multipliers first turns the
joint exponential moment into `E_v Π_{i,j} φ(t(±v_{i,k-j} ± v_{i,l-j}))`, `φ(x) = (1 + cosh x)/2`,
a product of edge factors on the shift graph `j ↦ (k - j, l - j)`; the matching bound
(`matching_bound`, `shift_colouring`) and the one-edge bound (`edge_norm_le`) then give
`J_g(|t|)` per edge.

## Main results

* `innerPoly_apply_eq`: coordinate `k` of `innerPoly a b` is `Σ_i Σ_j a_{i,j} · (negSign k j ·
  b_{i,k-j})`, the multiplier index outside.
* `sum_tern_exp`: the `CBD₁` multipliers integrate out of `exp (Σ (m - 1) u)` to `Π φ(u)`;
  `sum_tern_pair` is the case of two coordinates, with edge factors `pairPhi`.
* `pair_colouring`, `pair_reindex`, `pair_matching`, `pair_edges`: the matching bound on the
  pair graph over `Fin c × Fin 512`, and `J_g(|t|)` per edge.
* `bilinear_mgf_le` **(joint moment of two coordinates)**: at most `J_g(|t|)^{2 · 512 c}`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset Cslib
open scoped BigOperators

/-- The sign of entry `(k, j)` of a negacyclic matrix: `1` if `j ≤ k`, and `-1` if the index
`k - j` wraps around (`X^n = -1`). -/
def negSign {n : ℕ} (k j : Fin n) : ℝ := if j.val ≤ k.val then 1 else -1

/-- `negSign` is a sign. -/
theorem negSign_cases {n : ℕ} (k j : Fin n) : negSign k j = 1 ∨ negSign k j = -1 := by
  unfold negSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A sign times `negSign` is a sign. -/
theorem sign_mul_negSign {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k j : Fin n) :
    σ * negSign k j = 1 ∨ σ * negSign k j = -1 := by
  rcases hσ with rfl | rfl <;> rcases negSign_cases k j with h | h <;> rw [h] <;> norm_num

/-- **The multiplier index outside.** Coordinate `k` of the negacyclic inner product
`innerPoly a b = Σ_i a_i · b_i` is `Σ_i Σ_j a_{i,j} · (negSign k j · b_{i,k-j})`, `k - j` taken in
`Fin n`: coefficient `j` of `a_i` meets the coefficient `k - j` of `b_i`, negated on wrap-around. -/
theorem innerPoly_apply_eq {c n : ℕ} (a b : Fin c → Fin n → ℝ) (k : Fin n) :
    innerPoly a b k = ∑ i, ∑ j, a i j * (negSign k j * b i (k - j)) := by
  rw [innerPoly_comm]
  simp only [innerPoly, negacyclicMul, Finset.sum_apply, Matrix.mulVec, dotProduct, rotMatrix,
    Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold negSign
  split_ifs with h
  · have e : k - j = ⟨k.val - j.val, by omega⟩ := Fin.ext (Fin.coe_sub_iff_le.2 h)
    rw [e]
    ring
  · have e : k - j = ⟨n + k.val - j.val, by omega⟩ :=
      Fin.ext (Fin.coe_sub_iff_lt.2 (Nat.lt_of_not_le h))
    rw [e]
    ring

/-- **Integrating out the `CBD₁` multipliers.** For i.i.d. `CBD₁` indices `m_{i,j}` (coefficient
`m_{i,j} - 1`) and any real `u`, `E exp(Σ_{i,j} (m_{i,j} - 1) u_{i,j}) = Π_{i,j} φ(u_{i,j})`,
`φ(x) = (1 + cosh x)/2` (`cbd_mgf`, and independence twice, `sum_pi_prod`). -/
theorem sum_tern_exp {c n : ℕ} (u : Fin c → Fin n → ℝ) :
    ∑ m : Fin c → Fin n → Fin 3, (∏ i, ∏ j, (Instance.tern (m i j)).toReal) *
        Real.exp (∑ i, ∑ j, (((m i j : ℕ) : ℝ) - 1) * u i j) =
      ∏ i, ∏ j, (1 + Real.cosh (u i j)) / 2 := by
  have h1 : ∀ m : Fin c → Fin n → Fin 3,
      Real.exp (∑ i, ∑ j, (((m i j : ℕ) : ℝ) - 1) * u i j) =
        ∏ i, ∏ j, Real.exp (u i j * (((m i j : ℕ) : ℝ) - 1)) := by
    intro m
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.exp_sum]
    refine prod_congr rfl fun j _ => ?_
    rw [mul_comm]
  refine (sum_congr rfl fun m _ => by rw [h1 m]).trans ?_
  refine (sum_pi_prod (fun r : Fin n → Fin 3 => ∏ j, (Instance.tern (r j)).toReal)
    (fun i (r : Fin n → Fin 3) => ∏ j, Real.exp (u i j * (((r j : ℕ) : ℝ) - 1)))).trans ?_
  refine prod_congr rfl fun i _ => ?_
  refine (sum_pi_prod (fun a : Fin 3 => (Instance.tern a).toReal)
    (fun j (a : Fin 3) => Real.exp (u i j * (((a : ℕ) : ℝ) - 1)))).trans ?_
  refine prod_congr rfl fun j _ => ?_
  exact cbd_mgf (u i j)

/-- The edge factor of the pair moment: `φ(t(σ₁ negSign k j · Y a + σ₂ negSign l j · Y b))`,
`φ(x) = (1 + cosh x)/2`, for the edge `j` joining inputs `k - j` (value `a`) and `l - j`
(value `b`). -/
def pairPhi {X : Type*} (Y : X → ℝ) (t σ₁ σ₂ : ℝ) (k l j : Fin 512) (a b : X) : ℝ :=
  (1 + Real.cosh (t * (σ₁ * negSign k j * Y a + σ₂ * negSign l j * Y b))) / 2

/-- **The multipliers integrated out.** For fixed inputs `y`, the joint exponential moment of
coordinates `k` and `l` over the `CBD₁` multipliers is the product of the edge factors
`pairPhi` over all `(i, j)`. -/
theorem sum_tern_pair {c : ℕ} {X : Type*} (Y : X → ℝ) (y : Fin c → Fin 512 → X)
    (k l : Fin 512) (t σ₁ σ₂ : ℝ) :
    ∑ m : Fin c → Fin 512 → Fin 3, (∏ i, ∏ j, (Instance.tern (m i j)).toReal) *
        Real.exp (t * (σ₁ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) k +
          σ₂ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) l)) =
      ∏ i, ∏ j, pairPhi Y t σ₁ σ₂ k l j (y i (k - j)) (y i (l - j)) := by
  refine Eq.trans ?_ (sum_tern_exp fun i j =>
    t * (σ₁ * negSign k j * Y (y i (k - j)) + σ₂ * negSign l j * Y (y i (l - j))))
  refine sum_congr rfl fun m _ => ?_
  congr 2
  simp only [innerPoly_apply_eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- The edge colouring of the pair graph on `Fin c × Fin 512`: edge `(i, j)` joins `(i, k - j)`
and `(i, l - j)` and gets the colour of `j` from `shift_colouring`; within one colour class all
endpoints are distinct. -/
theorem pair_colouring {c : ℕ} (k l : Fin 512) (col : Fin 512 → Bool)
    (hcol : ∀ e e' : Fin 512, col e = col e' → ∀ s s' : Bool,
      (if s then k - e else l - e) = (if s' then k - e' else l - e') → e = e' ∧ s = s') :
    ∀ e e' : Fin c × Fin 512, col e.2 = col e'.2 → ∀ s s' : Bool,
      (if s then ((e.1, k - e.2) : Fin c × Fin 512) else (e.1, l - e.2)) =
        (if s' then ((e'.1, k - e'.2) : Fin c × Fin 512) else (e'.1, l - e'.2)) →
        e = e' ∧ s = s' := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hc s s' h
  have key : ∀ (i : Fin c) (j : Fin 512) (s : Bool),
      (if s then ((i, k - j) : Fin c × Fin 512) else (i, l - j)) =
        (i, if s then k - j else l - j) := by
    intro i j s
    cases s <;> rfl
  rw [key, key, Prod.mk.injEq] at h
  obtain ⟨hj, hs⟩ := hcol j j' hc s s' h.2
  exact ⟨Prod.ext h.1 hj, hs⟩

/-- Reindexing the inputs `y : Fin c → Fin 512 → X` as functions on `Fin c × Fin 512`. -/
theorem pair_reindex {c : ℕ} {X : Type*} [Fintype X] (ν : X → ℝ) (Y : X → ℝ)
    (k l : Fin 512) (t σ₁ σ₂ : ℝ) :
    ∑ y : Fin c → Fin 512 → X, (∏ i, ∏ j, ν (y i j)) *
        ∏ i, ∏ j, pairPhi Y t σ₁ σ₂ k l j (y i (k - j)) (y i (l - j)) =
      ∑ z : Fin c × Fin 512 → X, (∏ v, ν (z v)) *
        ∏ e : Fin c × Fin 512, pairPhi Y t σ₁ σ₂ k l e.2 (z (e.1, k - e.2)) (z (e.1, l - e.2)) := by
  refine Fintype.sum_equiv (Equiv.curry (Fin c) (Fin 512) X).symm _ _ fun y => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  rfl

/-- **The matching bound on the pair graph**: the expectation of the product of the edge factors
is at most the product of their `L²(ν ⊗ ν)` norms. -/
theorem pair_matching {c : ℕ} {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (Y : X → ℝ) (k l : Fin 512) (hkl : k ≠ l) (t σ₁ σ₂ : ℝ) :
    ∑ z : Fin c × Fin 512 → X, (∏ v, ν (z v)) *
        ∏ e : Fin c × Fin 512, pairPhi Y t σ₁ σ₂ k l e.2 (z (e.1, k - e.2)) (z (e.1, l - e.2)) ≤
      ∏ e : Fin c × Fin 512, √(∑ a, ∑ b, ν a * ν b * pairPhi Y t σ₁ σ₂ k l e.2 a b ^ 2) := by
  obtain ⟨col, hcol⟩ := shift_colouring k l hkl
  have h := matching_bound (V := Fin c × Fin 512) (E := Fin c × Fin 512) (X := X) ν hν hν1
    (fun e => (e.1, k - e.2)) (fun e => (e.1, l - e.2)) (fun e => col e.2)
    (pair_colouring k l col hcol) (fun e a b => pairPhi Y t σ₁ σ₂ k l e.2 a b)
  exact h

/-- **The edges**: each edge's `L²(ν ⊗ ν)` norm is at most `√(J_g(|t|)²)` (`edge_norm_le`), and
there are `512 c` edges. -/
theorem pair_edges {c : ℕ} {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (Y : X → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, ∑ x, ν x * Real.exp (s * Y x) ≤ g |s|)
    (k l : Fin 512) (t σ₁ σ₂ : ℝ) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ∏ e : Fin c × Fin 512, √(∑ a, ∑ b, ν a * ν b * pairPhi Y t σ₁ σ₂ k l e.2 a b ^ 2) ≤
      jsq g |t| ^ (c * 256) := by
  have hJ : 0 ≤ jsq g |t| := by
    unfold jsq
    positivity
  have hle : ∀ e : Fin c × Fin 512,
      √(∑ a, ∑ b, ν a * ν b * pairPhi Y t σ₁ σ₂ k l e.2 a b ^ 2) ≤ √(jsq g |t|) := by
    intro e
    apply Real.sqrt_le_sqrt
    have h := edge_norm_le ν hν hν1 Y g hg t (σ₁ * negSign k e.2) (σ₂ * negSign l e.2)
      (sign_mul_negSign hσ₁ k e.2) (sign_mul_negSign hσ₂ l e.2)
    exact h
  calc ∏ e : Fin c × Fin 512, √(∑ a, ∑ b, ν a * ν b * pairPhi Y t σ₁ σ₂ k l e.2 a b ^ 2)
      ≤ ∏ _e : Fin c × Fin 512, √(jsq g |t|) :=
        prod_le_prod₀ (fun e _ => Real.sqrt_nonneg _) fun e _ => hle e
    _ = √(jsq g |t|) ^ (c * 256 * 2) := by
        rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        congr 1
        ring
    _ = jsq g |t| ^ (c * 256) := by
        rw [pow_mul', Real.sq_sqrt hJ]

/-- **Joint moment of two coordinates of a negacyclic inner product** with `CBD₁` multipliers and
i.i.d. inputs `Y (y c j)`, `y c j ∼ ν`: at most `J_g(|t|)^{2 · 512 c}`. -/
theorem bilinear_mgf_le {c : ℕ} {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (Y : X → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, ∑ x, ν x * Real.exp (s * Y x) ≤ g |s|)
    (k l : Fin 512) (hkl : k ≠ l) (t σ₁ σ₂ : ℝ) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ∑ m : Fin c → Fin 512 → Fin 3, ∑ y : Fin c → Fin 512 → X,
      ((∏ i, ∏ j, (Instance.tern (m i j)).toReal) * ∏ i, ∏ j, ν (y i j)) *
        Real.exp (t * (σ₁ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) k +
          σ₂ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) l)) ≤
      jsq g |t| ^ (c * 256) := by
  have h1 : ∑ m : Fin c → Fin 512 → Fin 3, ∑ y : Fin c → Fin 512 → X,
      ((∏ i, ∏ j, (Instance.tern (m i j)).toReal) * ∏ i, ∏ j, ν (y i j)) *
        Real.exp (t * (σ₁ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) k +
          σ₂ * innerPoly (fun i j => ((m i j : ℕ) : ℝ) - 1) (fun i j => Y (y i j)) l)) =
      ∑ y : Fin c → Fin 512 → X, (∏ i, ∏ j, ν (y i j)) *
        ∏ i, ∏ j, pairPhi Y t σ₁ σ₂ k l j (y i (k - j)) (y i (l - j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_tern_pair Y y k l t σ₁ σ₂, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [h1, pair_reindex]
  exact (pair_matching ν hν hν1 Y k l hkl t σ₁ σ₂).trans
    (pair_edges ν hν hν1 Y g hg k l t σ₁ σ₂ hσ₁ hσ₂)

end QromOT.BatchOT.DecBound
