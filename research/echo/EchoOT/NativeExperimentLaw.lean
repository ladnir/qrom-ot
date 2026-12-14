module

public import EchoOT.ProofInterface
public import EchoOT.LocalUC
import all EchoOT.LocalUC

/-! A native real experiment as ordinary expectations over its exact setup,
table and tapes. The equality applies to every static corruption. -/
public section
namespace EchoOT.NativeExperimentLaw
open LocalUC ProofInterface Finset
open scoped BigOperators

private theorem ofReal_average {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ)
    (positive : ∀ x, 0 ≤ f x) :
    LocalUC.Instance.average d (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (average d f) := by
  unfold LocalUC.Instance.average
  rw [tsum_fintype]
  have finite (x : X) : d x * ENNReal.ofReal (f x) ≠ ⊤ :=
    ENNReal.mul_ne_top (d.apply_ne_top x) ENNReal.ofReal_ne_top
  have finSum := ENNReal.sum_ne_top.mpr (fun x (_ : x ∈ univ) => finite x)
  rw [← ENNReal.ofReal_toReal finSum, ENNReal.toReal_sum (fun x _ => finite x)]
  apply congrArg ENNReal.ofReal
  apply sum_congr rfl
  intro x _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (positive x)]

theorem nonnegative {X : Type} [Fintype X] (d : PMF X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ average d f := (average_const _ 0).symm.le.trans (average_mono _ h)

variable {O : Oracle} (I : Instance O) (i : ℕ) (C : Finset (Fin 2))
  (Z A : Controller O) {R : Type} [Fintype R] (v : EuclideanSpace ℂ (Joint Z A i R))
abbrev Tapes (pub : I.Public i) (H : O.Table i) :=
  Real.ReceiverTape ((I.routines i pub).bind H) × Real.SenderTape ((I.routines i pub).bind H)

noncomputable def fixed (pub : I.Public i) (H : O.Table i) (ts : Tapes I i pub H) : ℝ :=
  accept Z A (I.real i C pub H) (I.publicWord i C pub) {
    endpoint := Network.initial ts
    table := H
    envLeft := Z.activations.eval i
    sideLeft := A.activations.eval i} v

theorem real_mean [Fintype (I.Public i)] [Fintype (O.Table i)] [∀ pub H, Fintype (Tapes I i pub H)] :
    I.realAccept i C Z A v = average (I.setup i).eval fun pub => average (O.sample i) fun H =>
      average (I.realTapes i pub H).eval (fixed I i C Z A v pub H) := by
  let f := fixed I i C Z A v
  have pos (pub H ts) : 0 ≤ f pub H ts := (accept_bounds Z A _ _ _ v).1
  have inner (pub H) := ofReal_average (I.realTapes i pub H).eval _ (pos pub H)
  have mid pub := ofReal_average (O.sample i) _ (fun H => nonnegative (I.realTapes i pub H).eval (pos pub H))
  have outer := ofReal_average (I.setup i).eval _ (fun pub => nonnegative (O.sample i) (fun H => nonnegative (I.realTapes i pub H).eval (pos pub H)))
  change (Instance.average (I.setup i).eval (fun pub => Instance.average (O.sample i) fun H =>
    Instance.average (I.realTapes i pub H).eval fun ts => ENNReal.ofReal (f pub H ts))).toReal = _
  simp_rw [inner,mid]
  rw [outer,ENNReal.toReal_ofReal]
  apply nonnegative
  intro pub
  apply nonnegative
  intro H
  exact nonnegative _ (pos pub H)

end EchoOT.NativeExperimentLaw
