module

public import QromOT.Grouped.FreshPad
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Batching marginal comparisons with a shared offset

The offset is drawn only once. Conditional on it the groups use independent
coins. Each observation may include a different retained branch. The hidden
index type lists just the discarded branches of a group, in local order.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.GroupLaw
open Cslib.Probability.PMF MarginalCoupling
open scoped Cslib.Probability.PMF Classical

variable {D G A X L : Type} [Fintype G] [Fintype A] [Fintype L]
  [Fintype X] [Nonempty L]

abbrev Sample (X A L : Type) := PMF (X × (A → L))

def collect (p : G → Sample X A L) : Sample (G → X) (G × A) L :=
  (pi (α := fun _ : G => X × (A → L)) p).map fun z =>
    (fun i => (z i).1, fun j => (z j.1).2 j.2)

omit [Nonempty L] in
theorem collect_fst (p : G → Sample X A L) :
    (collect p).map Prod.fst = pi (α := fun _ : G => X) (fun i => (p i).map Prod.fst) := by
  rw [collect, PMF.map_comp, pi_map (α := fun _ : G => X × (A → L)) p (fun _ => Prod.fst)]
  rfl

theorem column (p : G → Sample X A L) (a : A)
    (hu : ∀ i, (p i).map (fun z => (z.1,z.2 a)) =
      reveal ((p i).map Prod.fst) (fun _ => uniformOfFintype L)) :
    (collect p).map (fun z => (z.1, fun i => z.2 (i,a))) =
      reveal ((collect p).map Prod.fst) (fun _ => uniformOfFintype (G → L)) := by
  let f := fun (_ : G) (z : X × (A → L)) => (z.1, z.2 a)
  let g := fun z : G → X × L => (fun i => (z i).1, fun i => (z i).2)
  have e : (collect p).map (fun z => (z.1, fun i => z.2 (i,a))) =
      (pi (α := fun _ : G => X × L) (fun i => (p i).map (f i))).map g := by
    rw [pi_map (α := fun _ : G => X × (A → L)) p f, PMF.map_comp, collect, PMF.map_comp]
    rfl
  rw [e, collect_fst]
  simp only [f, hu, reveal, g]
  rw [pi_bind_pair (α := fun _ : G => X) (β := fun _ => L)
    (fun i => (p i).map Prod.fst) (fun _ _ => uniformOfFintype L)]
  simp_rw [pi_uniformOfFintype (α := fun _ : G => L)]

theorem coordinate (p : G → Sample X A L)
    (hu : ∀ i a, (p i).map (fun z => (z.1,z.2 a)) =
      reveal ((p i).map Prod.fst) (fun _ => uniformOfFintype L)) (j : G × A) :
    (collect p).map (fun z => (z.1,z.2 j)) =
      reveal ((collect p).map Prod.fst) (fun _ => uniformOfFintype L) := by
  have e := congrArg (fun t : PMF ((G → X) × (G → L)) =>
    t.map (fun z => (z.1,z.2 j.1))) (column p j.2 (fun i => hu i j.2))
  rw [PMF.map_comp, reveal_coord, ← pi_uniformOfFintype (α := fun _ : G => L)] at e
  simp_rw [pi_map_eval (α := fun _ : G => L)] at e
  exact e

variable [Fintype D]

def batch (d : PMF D) (p : D → G → Sample X A L) : Sample (D × (G → X)) (G × A) L :=
  (reveal d (fun t => collect (p t))).map fun z => ((z.1,z.2.1),z.2.2)

omit [Nonempty L] [Fintype D] in
theorem batch_fst (d : PMF D) (p : D → G → Sample X A L) :
    (batch d p).map Prod.fst = reveal d (fun t => (collect (p t)).map Prod.fst) := by
  simp only [batch, reveal, PMF.map_comp, PMF.map_bind, Function.comp_def]

omit [Fintype D] in
theorem batch_coordinate (d : PMF D) (p : D → G → Sample X A L)
    (hu : ∀ t i a, (p t i).map (fun z => (z.1,z.2 a)) =
      reveal ((p t i).map Prod.fst) (fun _ => uniformOfFintype L)) (j : G × A) :
    (batch d p).map (fun z => (z.1,z.2 j)) =
      reveal ((batch d p).map Prod.fst) (fun _ => uniformOfFintype L) := by
  rw [batch_fst]
  have e := fun t => coordinate (p t) (hu t) j
  calc
    _ = d.bind (fun t => ((collect (p t)).map (fun z => (z.1,z.2 j))).map
          (fun z => ((t,z.1),z.2))) := by
      simp only [batch, reveal, PMF.map_comp, PMF.map_bind, Function.comp_def]
    _ = _ := by
      simp only [e, reveal, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]

omit [Nonempty L] in
theorem batch_distance (d : PMF D) (p q : D → G → Sample X A L) :
    dist (batch d p) (batch d q) ≤ ∑ i, average d (fun t => dist (p t i) (q t i)) := by
  let f := fun z : D × (G → X × (A → L)) =>
    ((z.1, fun i => (z.2 i).1), fun j : G × A => (z.2 j.1).2 j.2)
  have eq (r : D → G → Sample X A L) :
      batch d r = (reveal d (fun t => pi (α := fun _ : G => X × (A → L)) (r t))).map f := by
    simp only [batch, reveal, collect, PMF.map_bind, PMF.map_comp, Function.comp_def, f]
  rw [eq p,eq q]
  refine (dist_map_le _ _ _).trans ?_
  simpa only [reveal, dist_bind_pair, average] using
    (dist_bind_pair_pi_le_sum (α := fun _ : G => X × (A → L)) d p q)


/-- Marginal error for one discarded branch under a fixed offset. -/
def error (p : Sample X A L) (a : A) : ℝ :=
  dist (p.map (fun z => (z.1,z.2 a))) (reveal (p.map Prod.fst) (fun _ => uniformOfFintype L))

/-- Per-group errors can be averaged over the shared offset. -/
theorem compare (d : PMF D) (p : D → G → Sample X A L) :
    ∃ q : Sample (D × (G → X)) (G × A) L,
      q.map Prod.fst = (batch d p).map Prod.fst ∧
      (∀ j, q.map (fun z => (z.1,z.2 j)) =
        reveal (q.map Prod.fst) (fun _ => uniformOfFintype L)) ∧
      dist (batch d p) q ≤ ∑ i, ∑ a, average d (fun t => error (p t i) a) := by
  choose q hx hu hc using fun t i =>
    exists_marginals (p t i) (fun _ _ => uniformOfFintype L)
  refine ⟨batch d q, ?_, batch_coordinate d q (fun t i a => ?_), ?_⟩
  · simp only [batch_fst, collect_fst, hx]
  · rw [hx]
    exact hu t i a
  · refine (batch_distance d p q).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (average_mono d (f := fun t => dist (p t i) (q t i))
      (g := fun t => ∑ a, error (p t i) a) (fun t => hc t i)).trans_eq ?_
    simp only [average, Finset.mul_sum]
    exact Finset.sum_comm

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap Finset
open scoped BigOperators

variable {a b : ℕ} {W R Y : Type} [Fintype Y] [Nonempty Y] [Wires W]
  [Fintype R] [DecidableEq R]

/-- All groups together incur a single quantum comparison. The shared
offset and all observations are available to both the state and caller. -/
theorem detach (d : PMF D) (p : D → G → Sample X A L)
    (decode : Word a → Option ((G × A) × L)) (enc : G × A → L → Y → Word b)
    (ρ : (D × (G → X)) → Init W R) (Z : (D × (G → X)) → (G × A → Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ x v, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z x v) Q) :
    |average (batch d p) (fun z => 𝔼 t : FreshPad.Coins (G × A) L Y,
      (run decode enc (ρ z.1) t.1 (Z z.1 (FreshPad.read z.2 t.1)) true).toReal) -
      average ((batch d p).map Prod.fst) (fun x => 𝔼 t : FreshPad.Coins (G × A) L Y,
        (run decode enc (ρ x) t.1 (Z x t.2) true).toReal)| ≤
      (∑ i, ∑ j, average d (fun t => error (p t i) j)) + Q * 2 / √(Fintype.card L) := by
  obtain ⟨q,hx,hu,hc⟩ := compare d p
  have h := FreshPad.detach decode enc (batch d p) q hu ρ Z hq
  rw [hx] at h
  exact h.trans (add_le_add hc le_rfl)

end QromOT.BatchOT.Grouped.GroupLaw
