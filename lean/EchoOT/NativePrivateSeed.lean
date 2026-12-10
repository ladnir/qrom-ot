module

public import EchoOT.NativeVirtualCoupling
public import EchoOT.NativeReference
import all EchoOT.LocalUC
import all EchoOT.CircuitPort

/-! A private sampled label may be measured at its installation without
changing the native acceptance law, provided the future side branches
preserve that register. Every displayed probability comes from the
actual native scheduler and its retained state. -/

public section

namespace EchoOT.LocalUC.NativePrivateSeed

open Finset
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T R Seed : Type} [Fintype R]
variable (Z S : Controller O) (read : S.Memory n → Seed)

abbrev State := EuclideanSpace ℂ (Joint Z S n R)

@[expose] noncomputable def project (seed : Seed) (v : State (R := R) (n := n) Z S) :
    State (R := R) (n := n) Z S := by
  classical
  exact WithLp.toLp 2 fun x => if read x.2.1 = seed then v.ofLp x else 0

private theorem partition_norm [Fintype Seed] (v : State (R := R) (n := n) Z S) :
    ∑ seed, ‖project Z S read seed v‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq, project, apply_ite norm,
    norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp

private theorem environment_project (seed : Seed) (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (v : State (R := R) (n := n) Z S) :
    project Z S read seed (envBranch Z S x H o v) = envBranch Z S x H o (project Z S read seed v) := by
  classical
  ext q
  obtain ⟨z,a,r⟩ := q
  have fiber :
      ClassicalPort.residual (a,r) (Controller.inputOrder Z n x (S.Memory n × R)
        (envOrder Z S (project Z S read seed v))) =
        if read a = seed then ClassicalPort.residual (a,r)
          (Controller.inputOrder Z n x (S.Memory n × R) (envOrder Z S v)) else 0 := by
    ext q
    let y := (Equiv.arrowCongr (finCongr (Z.input_width n x.length)).symm (Equiv.refl Bool)).symm q
    have l : (ClassicalPort.residual (a,r) (Controller.inputOrder Z n x (S.Memory n × R)
        (envOrder Z S (project Z S read seed v)))).ofLp q =
          if read a = seed then v.ofLp (y,a,r) else 0 := rfl
    have rr : (ClassicalPort.residual (a,r) (Controller.inputOrder Z n x (S.Memory n × R)
        (envOrder Z S v))).ofLp q = v.ofLp (y,a,r) := rfl
    by_cases same : read a = seed <;> simp [same, l, rr]
  let readout := (Equiv.arrowCongr (Controller.suffixWires Z n x) (Equiv.refl Bool)).symm z
  let runner := CircuitPort.branch Z.circuit n x (Z.table n x H) o
  change (if read a = seed then runner
      (ClassicalPort.residual (a,r) (Controller.inputOrder Z n x (S.Memory n × R)
        (envOrder Z S v))) readout else 0) = runner
      (ClassicalPort.residual (a,r) (Controller.inputOrder Z n x (S.Memory n × R)
        (envOrder Z S (project Z S read seed v)))) readout
  rw [fiber]
  by_cases same : read a = seed <;> simp [same]
/-- The invariant is checked on actual post-installation branches. At
earlier phases the same controller can still initialize the private
register, so its gate sequence need not preserve the label globally. -/
structure Retained (M : Endpoint O n T) (pub : Word) where
  safe : Cursor O n T → State (R := R) (n := n) Z S → Prop
  environment : ∀ s v, safe s v → s.next = .environment → s.envLeft ≠ 0 →
    let x := Z.read n (frame pub s.mail)
    ∀ o : Z.Outcome n x, ∀ t, envStep M s (EnvAction.decode (List.ofFn o)) = .resume t →
      safe t (envBranch Z S x s.table o v)
  timeout : ∀ s v, safe s v → s.next = .side → s.sideLeft = 0 →
    safe (HonestSimulation.Role.exitSide s) v
  side : ∀ s v, safe s v → s.next = .side → s.sideLeft ≠ 0 →
    let x := S.read n (frame pub s.mail)
    ∀ o : S.Outcome n x, safe (sideStep M s (SideAction.decode (List.ofFn o)))
      (sideBranch Z S x s.table o v)
  preserves : ∀ s v, safe s v → s.next = .side → s.sideLeft ≠ 0 →
    let x := S.read n (frame pub s.mail)
    ∀ seed (o : S.Outcome n x),
      project Z S read seed (sideBranch Z S x s.table o v) =
        sideBranch Z S x s.table o (project Z S read seed v)

/-- Conditional execution can be summed over a frozen private tape label.
Only the physical side circuit needs to certify preservation. It is automatic
for environment activations even when the controllers are entangled. -/
theorem accept_project [Fintype Seed] (M : Endpoint O n T) (pub : Word)
    (L : Retained (R := R) Z S read M pub)
    (s : Cursor O n T) (v : State (R := R) (n := n) Z S) (ready : L.safe s v) :
    accept Z S M pub s v = ∑ seed, accept Z S M pub s (project Z S read seed v) := by
  refine accept.induct Z S M pub (fun s v => L.safe s v →
    accept Z S M pub s v = ∑ seed, accept Z S M pub s (project Z S read seed v))
    ?_ ?_ ?_ ?_ s v ready
  · intro s v owner left safe
    simp [accept_environment Z S M pub s _ owner, left]
  · intro s v owner left x ih safe
    simp only [accept_environment Z S M pub s _ owner, left, ↓reduceIte]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
    | done b =>
      cases b
      · simp
      · simpa only [↓reduceIte, environment_project] using (partition_norm Z S read (envBranch Z S x s.table o v)).symm
    | resume next =>
      simpa only [environment_project] using ih o next h (L.environment s v safe owner left o next h)
  · intro s v owner left ih safe
    simpa only [accept_side Z S M pub s _ owner, left, ↓reduceIte] using ih (L.timeout s v safe owner left)
  · intro s v owner left x ih safe
    simp only [accept_side Z S M pub s _ owner, left, ↓reduceIte]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    have applyIH := ih o (L.side s v safe owner left o)
    dsimp only [x] at applyIH
    simpa only [L.preserves s v safe owner left] using applyIH

variable {U : Type} (A : Controller O)

open HonestSimulation.Role NativeVirtualCoupling ProofInterface in
/-- Convert the ideal native branch at the installed sampler to the exact
mixture of table-changing virtual executions. The factors are the local
physical sampler residuals. No acceptance law is required of the layout. -/
theorem accept_sampled [Fintype Seed] (M : Endpoint O n T)
    (virtualEndpoint : Seed → Endpoint O n U)
    (step : Seed → VirtualStepper O n U) (pub : Word)
    (L : Retained (R := R) Z S read M pub)
    (C : ∀ seed, Coupling Z A S (R := R) (virtualEndpoint seed) M (step seed) pub)
    (s : Cursor O n T) (u : State (R := R) (n := n) Z S) (ready : L.safe s u)
    (law : PMF Seed) (t : Seed → Cursor O n U) (v : EuclideanSpace ℂ (Joint Z A n R))
    (conditional : Seed → State (R := R) (n := n) Z S)
    (factors : ∀ seed, project Z S read seed u = (Real.sqrt (law seed).toReal : ℂ) • conditional seed)
    (related : ∀ seed ∈ law.support, (C seed).related (t seed) v s (conditional seed)) :
    accept Z S M pub s u = average law (fun seed => virtualAccept Z A (virtualEndpoint seed) (step seed) pub (t seed) v) := by
  rw [accept_project Z S read M pub L s u ready]
  unfold average
  apply sum_congr rfl
  intro seed _
  by_cases used : seed ∈ law.support
  · rw [factors, NativeReference.accept_smul,
      ← Coupling.accept_eq Z A S (virtualEndpoint seed) M (step seed) pub (C seed) (t seed) v s
        (conditional seed) (related seed used)]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
  · have empty : law seed = 0 := by
      change ¬ (law seed ≠ 0) at used
      exact not_not.mp used
    rw [factors, NativeReference.accept_smul, empty]
    simp
end EchoOT.LocalUC.NativePrivateSeed

