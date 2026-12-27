module

public import QromOT.Grouped.WeightedQuery
public import QromOT.Grouped.MarginalCoupling
public import QromOT.Algebra.Average
import Mathlib.Tactic.Linarith

/-!
# Detaching a correlated vector of pad reads

The fresh table contains the discarded branches only. Every other cell,
including any retained pad, is available to the caller through the residual
answer function. The caller receives the pad values and the public view,
and can then make adaptive quantum queries to the entire oracle.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.FreshPad
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability.PMF
open PadSwap Finset MarginalCoupling
open scoped BigOperators Classical Cslib.Probability.PMF

variable {J L Y W R X : Type} {a b : ℕ}

abbrev Coins (J L Y : Type) := (J → L → Y) × (J → Y)

def read (u : J → L) (T : J → L → Y) (j : J) : Y := T j (u j)

variable [DecidableEq L]

def patch (u : J → L) (z : Coins J L Y) (j : J) : L → Y :=
  Function.update (z.1 j) (u j) (z.2 j)

theorem exchange_twice (u : J → L) :
    Function.Involutive (fun z : Coins J L Y => (patch u z, read u z.1)) := by
  intro z
  apply Prod.ext
  · funext j l
    by_cases e : l = u j <;> simp [patch, read, e]
  · funext j
    simp [patch, read]

def exchange (u : J → L) : Equiv.Perm (Coins J L Y) :=
  (exchange_twice u).toPerm

variable [Fintype J] [DecidableEq J] [Fintype L] [Nonempty L]
  (decode : Word a → Option (J × L)) (enc : J → L → Y → Word b)

def hit (u : J → L) : Set (Word a) := {x | ∃ j, decode x = some (j, u j)}

private theorem occupancy (p : PMF (J → L)) (hu : ∀ j, p.map (· j) = uniformOfFintype L)
    (x : Word a) :
    (∑ u, if x ∈ hit decode u then (p u).toReal else 0) ≤ (Fintype.card L : ℝ)⁻¹ := by
  cases h : decode x with
  | none => simp [hit, h]
  | some t =>
    obtain ⟨j,l⟩ := t
    have ht := map_apply_toReal p (· j) l
    rw [hu, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at ht
    simpa [hit, h] using ht.symm.le

omit [Fintype J] [DecidableEq J] [Fintype L] [Nonempty L] in
private theorem off (z : Coins J L Y) (u : J → L) (rest : Query a b)
    (x : Word a) (hx : x ∉ hit decode u) :
    answer decode enc (patch u z) rest x = answer decode enc z.1 rest x := by
  unfold answer
  cases h : decode x with
  | none => rfl
  | some t =>
    obtain ⟨j,l⟩ := t
    have ne : l ≠ u j := fun e => hx ⟨j, by rw [h,e]⟩
    simp [patch, ne]

variable [Fintype Y] [Nonempty Y] [Wires W] [Fintype R] [DecidableEq R]

/-- One loss for the entire vector, even when all seeds coincide. -/
theorem uniform (p : PMF (J → L)) (hu : ∀ j, p.map (· j) = uniformOfFintype L)
    (ρ : Init W R) (Z : (J → Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ v, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z v) Q) :
    |average p (fun u => 𝔼 z : Coins J L Y,
      (run decode enc ρ z.1 (Z (read u z.1)) true).toReal) -
      (𝔼 z : Coins J L Y, (run decode enc ρ z.1 (Z z.2) true).toReal)| ≤
        Q * 2 / √(Fintype.card L) := by
  let f := fun (u : J → L) (z : Coins J L Y) =>
    (run decode enc ρ (patch u z) (Z z.2) true).toReal
  have relabel (u : J → L) : (𝔼 z : Coins J L Y,
      (run decode enc ρ z.1 (Z (read u z.1)) true).toReal) = 𝔼 z, f u z := by
    refine Fintype.expect_equiv (exchange u) _ _ fun z => ?_
    have he : patch u (exchange u z) = z.1 := congrArg Prod.fst (exchange_twice u z)
    exact congrArg (fun T => (run decode enc ρ T (Z (read u z.1)) true).toReal) he.symm
  simp_rw [relabel, ← average_uniform]
  rw [average_comm p _ f]
  apply average_gap_le
  intro z
  have h := WeightedQuery.mean decode enc ρ (Z z.2) p z.1 (fun u => patch u z)
    (hit decode) (by positivity : (0:ℝ) ≤ (Fintype.card L : ℝ)⁻¹)
    (occupancy decode p hu) (off decode enc z) (hq z.2)
  rw [Real.sqrt_inv, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h


variable [Fintype X]

/-- For probability-valued tests the statistical distance is charged once. -/
theorem change_law (p q : PMF X) (F : X → ℝ) (h : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    |average p F - average q F| ≤ dist p q := by
  have h' := abs_sum_mul_sub_le p q (fun x => F x - 1/2)
    (bound := 1/2) (fun x => by
      obtain ⟨lo,hi⟩ := h x
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul,
    sub_sub_sub_cancel_right] at h'
  norm_num at h'
  exact h'

omit [DecidableEq L] [Fintype L] [Nonempty L] [Fintype X] in
private theorem kernel_eq (m : PMF X) (k k' : X → PMF L)
    (h : reveal m k = reveal m k') (x : X) (hx : x ∈ m.support) : k x = k' x := by
  have he := congrArg (fun d : PMF (X × L) => conditionalSnd d x) h
  change conditionalSnd (reveal m k) x = conditionalSnd (reveal m k') x at he
  rw [reveal, reveal, conditionalSnd_bind_pair m k x hx,
    conditionalSnd_bind_pair m k' x hx] at he
  exact he

set_option maxHeartbeats 750000 in
/-- A normalized comparison law can contain arbitrary public side information.
The conditional quantum state may depend on all this information. -/
theorem conditioned (p : PMF (X × (J → L)))
    (hu : ∀ j, p.map (fun z => (z.1,z.2 j)) =
      reveal (p.map Prod.fst) (fun _ => uniformOfFintype L))
    (ρ : X → Init W R) (Z : X → (J → Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ x v, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z x v) Q) :
    |average p (fun z => 𝔼 t : Coins J L Y,
      (run decode enc (ρ z.1) t.1 (Z z.1 (read z.2 t.1)) true).toReal) -
      average (p.map Prod.fst) (fun x => 𝔼 t : Coins J L Y,
        (run decode enc (ρ x) t.1 (Z x t.2) true).toReal)| ≤
        Q * 2 / √(Fintype.card L) := by
  let m := p.map Prod.fst
  let k := conditionalSnd p
  have eq : reveal m k = p := bind_conditionalSnd p
  have coord (x : X) (hx : x ∈ m.support) (j : J) :
      (k x).map (· j) = uniformOfFintype L := by
    have hh : reveal m (fun x => (k x).map (· j)) =
        reveal m (fun _ => uniformOfFintype L) := by
      rw [← reveal_coord, eq]
      exact hu j
    exact kernel_eq m (fun y => (k y).map (· j)) (fun _ => uniformOfFintype L) hh x hx
  conv => lhs; arg 1; lhs; arg 1; rw [← eq]
  rw [reveal, average_bind]
  simp_rw [average_map (k _)]
  unfold average
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (average_const m (Q * 2 / √(Fintype.card L))).le
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hx : x ∈ m.support
  · exact mul_le_mul_of_nonneg_left (uniform decode enc (k x) (coord x hx) (ρ x) (Z x) (hq x))
      ENNReal.toReal_nonneg
  · have hz : m x = 0 := by simpa only [PMF.mem_support_iff, not_ne_iff] using hx
    simp only [hz, ENNReal.toReal_zero, zero_mul, le_refl]

/-- Replace all discarded reads at once, paying for the *joint* distance
to any law with the required individual conditional marginals. -/
theorem detach (p q : PMF (X × (J → L)))
    (hu : ∀ j, q.map (fun z => (z.1,z.2 j)) =
      reveal (q.map Prod.fst) (fun _ => uniformOfFintype L))
    (ρ : X → Init W R) (Z : X → (J → Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ x v, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z x v) Q) :
    |average p (fun z => 𝔼 t : Coins J L Y,
      (run decode enc (ρ z.1) t.1 (Z z.1 (read z.2 t.1)) true).toReal) -
      average (q.map Prod.fst) (fun x => 𝔼 t : Coins J L Y,
        (run decode enc (ρ x) t.1 (Z x t.2) true).toReal)| ≤
        dist p q + Q * 2 / √(Fintype.card L) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (change_law p q _ ?_)
    (conditioned decode enc q hu ρ Z hq))
  intro z
  exact ⟨expect_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    expect_le univ_nonempty (fun _ _ => toReal_apply_le_one _ _)⟩

set_option maxHeartbeats 650000 in
/-- Marginal hiding suffices, including comparison distributions that
change the public hint. No joint uniformity of the discarded seeds is used. -/
theorem marginal (p : PMF (X × (J → L))) (view : J → PMF X)
    (ρ : X → Init W R) (Z : X → (J → Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ x v, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z x v) Q) :
    |average p (fun z => 𝔼 t : Coins J L Y,
      (run decode enc (ρ z.1) t.1 (Z z.1 (read z.2 t.1)) true).toReal) -
      average (p.map Prod.fst) (fun x => 𝔼 t : Coins J L Y,
        (run decode enc (ρ x) t.1 (Z x t.2) true).toReal)| ≤
      2 * (∑ j, dist (p.map (fun z => (z.1, z.2 j)))
        (reveal (view j) (fun _ => uniformOfFintype L))) +
        Q * 2 / √(Fintype.card L) := by
  obtain ⟨q,hx,hu,hcost⟩ := exists_uniform_marginals p view
  have h := detach decode enc p q (fun j => by rw [hx]; exact hu j) ρ Z hq
  rw [hx] at h
  rw [Subsingleton.elim (fun a b : J => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq J)] at hcost
  exact h.trans (add_le_add hcost le_rfl)

end QromOT.BatchOT.Grouped.FreshPad
