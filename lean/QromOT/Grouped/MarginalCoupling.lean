module

public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Union

/-!
# Coupling the hidden seeds of a group

A sender produces a public view and a vector of seeds. Include any retained seed in
the view, and index only the discarded seeds by `I`. We change those seeds so each
individual seed has the prescribed law given the view. The resulting seeds may
remain correlated. The joint statistical cost is at most the sum of the individual
costs. The proof uses conditional distributions only to compare experiments.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.MarginalCoupling

open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF Classical

variable {I L X : Type*}

/-- Draw the public observation and keep it alongside the sample from the kernel. -/
def reveal {Y : Type*} (p : PMF X) (k : X → PMF Y) : PMF (X × Y) :=
  p.bind fun x => (k x).map (x, ·)

theorem reveal_fst {Y : Type*} (p : PMF X) (k : X → PMF Y) :
    (reveal p k).map Prod.fst = p := by
  simp only [reveal, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact (bind_map_const p k id).trans (PMF.map_id p)

/-- Observing just the public view and one coordinate commutes with sampling the view. -/
theorem reveal_coord (p : PMF X) (k : X → PMF (I → L)) (i : I) :
    (reveal p k).map (fun z => (z.1, z.2 i)) =
      reveal p (fun x => (k x).map (fun v => v i)) := by
  simp only [reveal, PMF.map_bind, PMF.map_comp, Function.comp_def]

variable [Fintype I] [Fintype L]

/-- Lift prescribed couplings of each original marginal to a single coupling of vectors.
Only the new draws conditioned on the original vector use a product distribution. -/
theorem lift (p : PMF (I → L)) (w : I → PMF (L × L))
    (hw : ∀ i, (w i).map Prod.fst = p.map (fun v => v i)) :
    ∃ joint : PMF ((I → L) × (I → L)), joint.map Prod.fst = p ∧
      ∀ i, joint.map (fun z => (z.1 i, z.2 i)) = w i := by
  let k (v : I → L) : PMF (I → L) :=
    pi (α := fun _ : I => L) (fun i => conditionalSnd (w i) (v i))
  refine ⟨reveal p k, reveal_fst p k, fun i => ?_⟩
  have h (v : I → L) : (k v).map (fun u => u i) = conditionalSnd (w i) (v i) :=
    pi_map_eval (α := fun _ : I => L) _ i
  calc
    _ = (p.map (fun v => v i)).bind
          (fun a => (conditionalSnd (w i) a).map (a, ·)) := by
      rw [reveal, PMF.map_bind, PMF.bind_map]
      apply congrArg p.bind
      funext v
      dsimp only [Function.comp_apply]
      rw [← h v]
      simp only [PMF.map_comp, Function.comp_def]
    _ = w i := by rw [← hw i, bind_conditionalSnd]

/-- The coordinates of the coupling are optimal simultaneously. Its probability
of changing any entry is bounded by the sum of the marginal distances. -/
theorem exists_coordinate_coupling (p : PMF (I → L)) (target : I → PMF L) :
    ∃ joint : PMF ((I → L) × (I → L)), joint.map Prod.fst = p ∧
      (∀ i, joint.map (fun z => z.2 i) = target i) ∧
      (∀ i, (joint.toOuterMeasure {z | z.1 i ≠ z.2 i}).toReal =
        dist (p.map (fun v => v i)) (target i)) ∧
      (joint.toOuterMeasure {z | z.1 ≠ z.2}).toReal ≤
        ∑ i, dist (p.map (fun v => v i)) (target i) := by
  choose w hw using fun i =>
    exists_coupling_toReal_eq_dist (p.map (fun v => v i)) (target i)
  obtain ⟨joint, left, coords⟩ := lift p w (fun i => (hw i).1)
  have right (i : I) : joint.map (fun z => z.2 i) = target i := by
    have eq := (hw i).2.1
    rw [← coords i, PMF.map_comp] at eq
    exact eq
  let bad (i : I) := {z : (I → L) × (I → L) | z.1 i ≠ z.2 i}
  have cost (i : I) : (joint.toOuterMeasure (bad i)).toReal =
      dist (p.map (fun v => v i)) (target i) := by
    have eq := (hw i).2.2
    rw [← coords i, PMF.toOuterMeasure_map_apply] at eq
    exact eq
  refine ⟨joint, left, right, cost, ?_⟩
  have union : {z : (I → L) × (I → L) | z.1 ≠ z.2} = ⋃ i ∈ Finset.univ, bad i := by
    ext z
    simp [bad, funext_iff]
  rw [union]
  exact (toOuterMeasure_toReal_biUnion_finset_le joint Finset.univ bad).trans_eq
    (Finset.sum_congr rfl fun i _ => cost i)

private theorem repair (p : PMF (I → L)) (target : I → PMF L) :
    ∃ q : PMF (I → L), (∀ i, q.map (fun v => v i) = target i) ∧
      dist p q ≤ ∑ i, dist (p.map (fun v => v i)) (target i) := by
  obtain ⟨joint, left, right, _, cost⟩ := exists_coordinate_coupling p target
  refine ⟨joint.map Prod.snd, fun i => ?_, ?_⟩
  · rw [PMF.map_comp]
    exact right i
  · have h := (dist_map_map_le joint Prod.fst Prod.snd).trans cost
    rwa [left] at h

variable [Fintype X]

/-- Simultaneously prescribe all individual conditional laws, leaving the public
observation unchanged. The cost uses joint distances including the observation,
so no bound conditioned on a specific (possibly rare) view is required. -/
theorem exists_marginals (p : PMF (X × (I → L))) (target : X → I → PMF L) :
    ∃ q : PMF (X × (I → L)), q.map Prod.fst = p.map Prod.fst ∧
      (∀ i, q.map (fun z => (z.1, z.2 i)) =
        reveal (p.map Prod.fst) (fun x => target x i)) ∧
      dist p q ≤ ∑ i, dist (p.map (fun z => (z.1, z.2 i)))
        (reveal (p.map Prod.fst) (fun x => target x i)) := by
  let m := p.map Prod.fst
  let k := conditionalSnd p
  have orig : reveal m k = p := bind_conditionalSnd p
  choose l hl using fun x => repair (k x) (target x)
  refine ⟨reveal m l, reveal_fst m l, fun i => ?_, ?_⟩
  · rw [reveal_coord, funext (fun x => (hl x).1 i)]
  · have coord (i : I) : p.map (fun z => (z.1, z.2 i)) =
        reveal m (fun x => (k x).map (fun v => v i)) :=
      orig ▸ reveal_coord m k i
    calc
      dist p (reveal m l) = ∑ x, (m x).toReal * dist (k x) (l x) :=
        congrArg (fun r => dist r (reveal m l)) orig.symm |>.trans (dist_bind_pair m k l)
      _ ≤ ∑ x, (m x).toReal * ∑ i, dist ((k x).map (fun v => v i)) (target x i) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hl x).2 ENNReal.toReal_nonneg
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coord i]
        exact (dist_bind_pair m _ _).symm

/-- If replacing one raw tail makes its seed uniform but changes the public
view, restoring the original view costs at most one more copy of the distance. -/
theorem restore_view (p : PMF (X × L)) (view : PMF X) (u : PMF L) :
    dist p (reveal (p.map Prod.fst) (fun _ => u)) ≤
      2 * dist p (reveal view (fun _ => u)) := by
  let q := reveal view (fun _ => u)
  have h : dist view (p.map Prod.fst) ≤ dist p q := by
    have h' := dist_map_le q p Prod.fst
    rw [show q.map Prod.fst = view from reveal_fst _ _, dist_comm q p] at h'
    exact h'
  rw [two_mul]
  exact (dist_triangle p q _).trans (add_le_add le_rfl
    ((dist_bind_le view (p.map Prod.fst) (fun x => u.map (x, ·))).trans h))

/-- With a separate comparison view for each discarded branch, obtain one
normalized law with the original view and individually uniform seeds. -/
theorem exists_uniform_marginals [Nonempty L] (p : PMF (X × (I → L))) (view : I → PMF X) :
    ∃ q : PMF (X × (I → L)), q.map Prod.fst = p.map Prod.fst ∧
      (∀ i, q.map (fun z => (z.1, z.2 i)) =
        reveal (p.map Prod.fst) (fun _ => uniformOfFintype L)) ∧
      dist p q ≤ 2 * ∑ i, dist (p.map (fun z => (z.1, z.2 i)))
        (reveal (view i) (fun _ => uniformOfFintype L)) := by
  obtain ⟨q, hq, hu, cost⟩ := exists_marginals p (fun _ _ => uniformOfFintype L)
  refine ⟨q, hq, hu, cost.trans ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := restore_view (p.map (fun z => (z.1, z.2 i))) (view i) (uniformOfFintype L)
  rw [PMF.map_comp] at h
  exact h

end QromOT.BatchOT.Grouped.MarginalCoupling
