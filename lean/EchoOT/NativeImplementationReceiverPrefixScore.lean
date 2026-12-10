module

public import EchoOT.NativeImplementationReceiverCutScore
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap

/-! A stopped native prefix can resume through a table-changing virtual
transition, with the same measured residual and original actor clocks. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC NativeReplay NativeVirtualCoupling
open HonestSimulation.Role (exitSide)
open scoped BigOperators Classical

section Transport

variable {O : Oracle} {n : ℕ} {X Y R : Type} [Fintype R]
  (Z A : Controller O) (left : Endpoint O n X) (right : Endpoint O n Y)
  (step : VirtualStepper O n Y) (pub : Word)
  (stop : Cursor O n X → NativeReplay.Request → Bool)
  (r : Cursor O n X → Cursor O n Y → Prop)
  (read : Leaf O n X → World Z A (R := R) n → ℝ)

structure PrefixTransport : Prop where
  fields : ∀ s t, r s t → s.next = t.next ∧ s.envLeft = t.envLeft ∧ s.sideLeft = t.sideLeft ∧
    s.mail = t.mail ∧ s.table = t.table
  idle : ∀ s t, r s t → r (exitSide s) (exitSide t)
  env : ∀ s t a, r s t → stop s (.environment a) = false ∧
    match envStep left s a,envStep right t a with
    | .done a,.done b => a = b
    | .resume x,.resume y => r x y
    | _,_ => False
  side : ∀ s t a, r s t → stop s (.side a) = false → r (sideStep left s a) (step.step t a)
  boundary : ∀ s t a, r s t → stop s (.side a) = true → ∀ ψ,
    read (.pending s (.side a)) ψ = virtualAccept Z A right step pub (step.step t a) ψ
  terminal : ∀ ψ, read .exhausted ψ = 0
  decision : ∀ b ψ, read (.output b) ψ = if b then ‖ψ‖^2 else 0

theorem score_virtual_prefix (C : PrefixTransport Z A left right step pub stop r read)
    (fuel : ℕ) (s : Cursor O n X) (t : Cursor O n Y) (same : r s t)
    (ψ : World Z A (R := R) n) (enough : s.rank < fuel) :
    (NativeReplay.run Z A left pub stop fuel s).score read ψ = virtualAccept Z A right step pub t ψ := by
  induction fuel generalizing s t ψ with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨owner,env,side,mail,table⟩ := C.fields s t same
    cases phase : s.next with
    | environment =>
      have there : t.next = .environment := owner.symm.trans phase
      rw [virtual_environment Z A right step pub t ψ there,← env,← mail,← table]
      by_cases clock : s.envLeft = 0
      · simp [runWith,phase,clock,Tree.score,C.terminal]
      · simp only [runWith,phase,clock,↓reduceIte,Tree.score,nativeEmitters,environment_residual]
        apply Finset.sum_congr rfl
        intro o _
        let a := EnvAction.decode (List.ofFn o)
        obtain ⟨no,aligned⟩ := C.env s t a same
        change (routeNode left stop s (.environment a) (NativeReplay.run Z A left pub stop fuel)).score read _ = _
        simp only [routeNode,no,Bool.false_eq_true,↓reduceIte,NativeReplay.Request.route]
        cases advance : envStep left s a with
        | done b =>
          cases rightStep : envStep right t a with
          | resume u => simp [advance,rightStep] at aligned
          | done b' =>
            have truth : b = b' := by simpa only [advance,rightStep] using aligned
            simp only [Tree.score,C.decision,truth]
        | resume u =>
          have smaller := envStep_rank left s a phase clock advance
          cases rightStep : envStep right t a with
          | done b => simp [advance,rightStep] at aligned
          | resume u' =>
            have pair : r u u' := by simpa only [advance,rightStep] using aligned
            have accept := ih u u' pair (envBranch Z A (Z.read n (frame pub s.mail)) s.table o ψ) (by omega)
            simpa only [a,rightStep] using accept
    | side =>
      have there : t.next = .side := owner.symm.trans phase
      rw [virtual_side Z A right step pub t ψ there,← side,← mail,← table]
      by_cases clock : s.sideLeft = 0
      · simp only [runWith,phase,clock,↓reduceIte]
        have smaller : (exitSide s).rank < fuel := by
          simp [Cursor.rank,phase] at enough ⊢
          omega
        simpa only [exitSide,clock] using ih _ _ (C.idle s t same) ψ smaller
      · simp only [runWith,phase,clock,↓reduceIte,Tree.score,nativeEmitters,side_residual]
        apply Finset.sum_congr rfl
        intro o _
        let a := SideAction.decode (List.ofFn o)
        change (routeNode left stop s (.side a) (NativeReplay.run Z A left pub stop fuel)).score read _ = _
        by_cases atCut : stop s (.side a)
        · simp only [routeNode,atCut,↓reduceIte,Tree.score]
          exact C.boundary s t a same atCut _
        · have miss := Bool.eq_false_iff.mpr atCut
          simp only [routeNode,atCut,NativeReplay.Request.route]
          have smaller := sideStep_rank left s a phase clock
          exact ih _ _ (C.side s t a same miss) _ (by omega)

end Transport
end EchoOT.NativeImplementation.Receiver
