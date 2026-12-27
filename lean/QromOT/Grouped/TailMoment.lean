module

public import QromOT.Grouped.GroupLaw
public import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.Conditioning
import Mathlib.Tactic.Linarith

/-!
# A conditional second moment for a joint sampler

The public head and sibling hints are arbitrary functions of the tape.
A pair of tapes needs a collision estimate only when it has the same side
information and different main tapes. Independent rounding coins may be
included in the full tape without counting them as extra entropy.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.TailMoment
open Cslib.Probability.PMF MarginalCoupling Finset
open scoped Classical Cslib.Probability.PMF BigOperators

variable {X V T S M : Type} [Fintype X] [Fintype V] [Nonempty V]

/-- Squared statistical distance from resampling the tail, bounded by
the excess collision probability within the public fibers. -/
theorem excess (p : PMF (X × V)) :
    4 * dist p (reveal (p.map Prod.fst) (fun _ => uniformOfFintype V)) ^ 2 ≤
      Fintype.card (X × V) * (collisionProbability p -
        collisionProbability (p.map Prod.fst) * (Fintype.card V : ℝ)⁻¹) := by
  refine (four_mul_dist_sq_le_card_mul_sum_sq _ _).trans_eq ?_
  congr 1
  rw [collisionProbability_eq_sum, collisionProbability_eq_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  let m := (p.map Prod.fst x).toReal
  have e : ∑ v, (p (x,v)).toReal = m := by
    unfold m
    rw [map_fst_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [reveal, bind_map_prodMk_apply, uniformOfFintype_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, sub_sq, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum, e]
  unfold m
  field_simp
  ring

variable [Fintype T] [Fintype S] [DecidableEq V]

omit [Fintype X] in
/-- A collision of the main tapes pays full cost. On distinct main
tapes the target seed must be universal only on equal public fibers. -/
theorem collision (p : PMF T) (seed : PMF S) (main : T → M)
    (side : T → X) (tail : S → T → V)
    (h : ∀ x y, main x ≠ main y → side x = side y →
      average seed (fun s => if tail s x = tail s y then 1 else 0) ≤
        (Fintype.card V : ℝ)⁻¹) :
    average seed (fun s => collisionProbability (p.map (fun x => (side x, tail s x)))) ≤
      collisionProbability (p.map main) +
        collisionProbability (p.map side) * (Fintype.card V : ℝ)⁻¹ := by
  simp only [collisionProbability_map, average, mul_sum, sum_mul, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  let w := (p x).toReal * (p y).toReal
  have hn : 0 ≤ w := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have e : (∑ s, (seed s).toReal * w) = w := by rw [← sum_mul, sum_toReal, one_mul]
  by_cases hm : main x = main y
  · refine le_trans (b := w) (le_trans (sum_le_sum fun s _ => ?_) e.le) ?_
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      split
      · exact le_rfl
      · exact hn
    · simp only [hm, ite_true]
      apply le_add_of_nonneg_right
      split <;> positivity
  by_cases hx : side x = side y
  · have hh := mul_le_mul_of_nonneg_right (h x y hm hx) hn
    simp only [average, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul] at hh
    rw [mul_comm _ w] at hh
    simpa only [hm, hx, Prod.mk.injEq, true_and, ite_false, ite_true, zero_add, w] using hh
  · simp [hx,hm]


/-- A bound on joint collisions averaged over the target key and offset. -/
def Budget (p : PMF T) (seed : PMF S) (main : T → M)
    (side : T → X) (tail : S → T → V) : Prop :=
  average seed (fun s => collisionProbability (p.map (fun x => (side x, tail s x)))) ≤
    collisionProbability (p.map main) +
      collisionProbability (p.map side) * (Fintype.card V : ℝ)⁻¹

variable {R : Type} [Fintype R]

omit [Fintype X] [Nonempty V] in
private theorem cp {Y : Type} [DecidableEq Y] (p : PMF T) (f : T → Y) :
    collisionProbability (p.map f) =
      average p (fun x => average p (fun y => if f x = f y then 1 else 0)) := by
  simp only [collisionProbability_map, average, mul_sum, mul_ite, mul_one, mul_zero]

omit [Fintype X] [Nonempty V] in
private theorem avg_pair (p : PMF T) (q : PMF R)
    (f : T × R → T × R → ℝ) :
    average (reveal p (fun _ => q)) (fun x => average (reveal p (fun _ => q)) (f x)) =
      average p (fun x => average p (fun y =>
        average q (fun r => average q (fun t => f (x,r) (y,t)))) ) := by
  simp only [reveal,average_bind,average_map]
  congr 1
  funext x
  exact average_comm _ _ _

omit [Fintype X] [Nonempty V] in
/-- Rounding is independent between the two draws in the collision experiment.
In particular the conditional collision bound need not hold at fixed rounding coins. -/
theorem rounded (p : PMF T) (q : PMF R) (seed : PMF S) (main : T → M)
    (side : T → X) (tail : S → T × R → V)
    (h : ∀ x y, main x ≠ main y → side x = side y →
      average seed (fun s => average q (fun r => average q (fun t =>
        if tail s (x,r) = tail s (y,t) then 1 else 0))) ≤ (Fintype.card V : ℝ)⁻¹) :
    Budget (reveal p (fun _ => q)) seed (main ∘ Prod.fst) (side ∘ Prod.fst) tail := by
  have proj {Y : Type} (f : T → Y) : (reveal p (fun _ => q)).map (f ∘ Prod.fst) = p.map f := by
    rw [← PMF.map_comp, reveal_fst]
  rw [Budget,proj,proj]
  simp only [cp,avg_pair]
  rw [average_comm]
  have aux (x y : T) :
      average seed (fun s => average q (fun r => average q (fun t =>
        if (side x,tail s (x,r)) = (side y,tail s (y,t)) then 1 else 0))) ≤
      (if main x = main y then 1 else 0) +
        (if side x = side y then 1 else 0) * (Fintype.card V : ℝ)⁻¹ := by
    by_cases hx : side x = side y
    · by_cases hm : main x = main y
      · refine le_trans (b := 1) ?_ (by simp [hm,hx])
        have step {I : Type} [Fintype I] (d : PMF I) {f : I → ℝ} (hf : ∀ i, f i ≤ 1) :
            average d f ≤ 1 := (average_mono d hf).trans_eq (average_const d 1)
        refine step seed (fun s => step q (fun r => step q (fun t => ?_)))
        split <;> norm_num
      simpa only [Prod.mk.injEq,hx,true_and,hm,ite_false,ite_true,zero_add,one_mul] using h x y hm hx
    · simp [hx,average_const]; split <;> norm_num
  refine le_trans (b := average p (fun x => average p (fun y =>
    (if main x = main y then 1 else 0) +
      (if side x = side y then 1 else 0) * (Fintype.card V : ℝ)⁻¹))) ?_ ?_
  · refine average_mono p (fun x => ?_)
    rw [average_comm]
    exact average_mono p (aux x)
  · simp only [average, mul_add, sum_add_distrib, sum_mul, mul_assoc]
    exact le_rfl

omit [Fintype T] [DecidableEq V] in
/-- Conditional leftover hashing in the form required for clipping.
The square is taken before averaging over keys and offsets. -/
theorem raw (p : PMF T) (seed : PMF S) (main : T → M)
    (side : T → X) (tail : S → T → V)
    (h : Budget p seed main side tail) :
    4 * average seed (fun s => dist (p.map (fun x => (side x, tail s x)))
      (reveal (p.map side) (fun _ => uniformOfFintype V)) ^ 2) ≤
      Fintype.card (X × V) * collisionProbability (p.map main) := by
  let joint (s : S) := p.map (fun x => (side x, tail s x))
  let d (s : S) := dist (joint s) (reveal (p.map side) (fun _ => uniformOfFintype V))
  let c := collisionProbability (p.map side) * (Fintype.card V : ℝ)⁻¹
  have e (s : S) : 4 * d s ^ 2 ≤
      Fintype.card (X × V) * (collisionProbability (joint s) - c) := by
    have he := excess (joint s)
    have hh : (joint s).map Prod.fst = p.map side := by unfold joint; rw [PMF.map_comp]; rfl
    rw [hh] at he
    exact he
  calc
    _ = average seed (fun s => 4 * d s ^ 2) := by
      simp only [average, mul_sum, d, joint, mul_left_comm]
    _ ≤ _ := average_mono seed e
    _ = Fintype.card (X × V) * (average seed (fun s => collisionProbability (joint s)) - c) := by
      simp only [average, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
      rw [← mul_sum, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr h) (by positivity)


variable {H L A B : Type} [Fintype H] [Nonempty H] [Fintype L] [Nonempty L]
  [Fintype B]

/-- Publicly release any function of the old side information and the
hint. Restoring the actual public view costs at most a factor of two. -/
theorem hint (joint : PMF (X × (H × L))) (showHint : X → H → B) :
    let obs := joint.map (fun z => (showHint z.1 z.2.1,z.2.2))
    dist obs (reveal (obs.map Prod.fst) (fun _ => uniformOfFintype L)) ≤
      2 * dist joint (reveal (joint.map Prod.fst) (fun _ => uniformOfFintype (H × L))) := by
  intro obs
  let f := fun z : X × (H × L) => (showHint z.1 z.2.1,z.2.2)
  let view := (joint.map Prod.fst).bind fun x => (uniformOfFintype H).map (showHint x)
  have hm := dist_map_le joint (reveal (joint.map Prod.fst)
    (fun _ => uniformOfFintype (H × L))) f
  have eq : (reveal (joint.map Prod.fst) (fun _ => uniformOfFintype (H × L))).map f =
      reveal view (fun _ => uniformOfFintype L) := by
    simp only [view, reveal, ← uniformOfFintype_prod, PMF.map_comp, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, f]
  rw [eq] at hm
  exact (restore_view obs view _).trans (mul_le_mul_of_nonneg_left hm (by norm_num))

omit [Fintype T] in
/-- If the target raw tail is a hint and a seed, the per-coordinate
quantity in the grouped comparison has this second moment. The public
view can include the full retained seed and every sibling hint. -/
theorem hidden (p : PMF T) (seed : PMF S) (main : T → M) (side : T → X)
    (tail : S → T → H × L) (showHint : X → H → B)
    (joint : S → GroupLaw.Sample B A L) (a : A)
    (obs : ∀ s, (joint s).map (fun z => (z.1,z.2 a)) =
      p.map (fun t => (showHint (side t) (tail s t).1,(tail s t).2)))
    (h : Budget p seed main side tail) :
    average seed (fun s => GroupLaw.error (joint s) a ^ 2) ≤
      Fintype.card (X × (H × L)) * collisionProbability (p.map main) := by
  refine le_trans ?_ (raw p seed main side tail h)
  rw [average, average, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  let r := p.map (fun t => (side t, tail s t))
  have eq : (joint s).map (fun z => (z.1,z.2 a)) =
      r.map (fun z => (showHint z.1 z.2.1,z.2.2)) := by
    unfold r
    rw [PMF.map_comp]
    exact obs s
  have hh := hint r showHint
  dsimp only at hh
  rw [← eq, PMF.map_comp] at hh
  exact (pow_le_pow_left₀ dist_nonneg hh 2).trans_eq (by
    rw [mul_pow]
    norm_num
    unfold r
    rw [PMF.map_comp]
    rfl)

end QromOT.BatchOT.Grouped.TailMoment
