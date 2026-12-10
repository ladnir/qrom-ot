module

public import EchoOT.HonestSimulationDecisionScratch
import all EchoOT.LocalUC

/-!
# A fixed native slot order for the two outsider controllers

The physical compiler alternates environment and side slots. A slot that
does not own the cursor is idle. A matching slot executes precisely the
single native activation of that owner, or its exhausted-clock transition.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Alternating

open LocalUC
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T R : Type} [Fintype R]
variable (Z Adv : Controller O) (M : Endpoint O n T) (pub : Word)

@[expose] def alternate : Owner → Owner
  | .environment => .side
  | .side => .environment

@[expose] def potential (owner : Owner) (s : Cursor O n T) : ℕ :=
  2 * s.rank + if owner = s.next then 0 else 1

/-- The fixed-role observer's score uses the original native quantum
activations, port handlers, and residual amplitudes. -/
@[expose] noncomputable def score : ℕ → Owner → Cursor O n T → EuclideanSpace ℂ (Joint Z Adv n R) → ℝ
  | 0, _, _, _ => 0
  | slots+1, step, s, v =>
    if step ≠ s.next then score slots (alternate step) s v else
    match step with
    | .environment =>
      if s.envLeft = 0 then 0 else
        let x := Z.read n (frame pub s.mail)
        ∑ o, let v' := envBranch Z Adv x s.table o v
          match envStep M s (EnvAction.decode (List.ofFn o)) with
          | .done b => if b then ‖v'‖ ^ 2 else 0
          | .resume t => score slots .side t v'
    | .side =>
      if s.sideLeft = 0 then
        score slots .environment {s with next := .environment, mail := .inactive} v
      else
        let x := Adv.read n (frame pub s.mail)
        ∑ o, score slots .environment (sideStep M s (SideAction.decode (List.ofFn o)))
          (sideBranch Z Adv x s.table o v)

theorem potential_idle (step : Owner) (s : Cursor O n T) (idle : step ≠ s.next) :
    potential (alternate step) s < potential step s := by
  cases step <;> cases next : s.next <;> simp_all [potential, alternate]

theorem potential_active (step : Owner) (s t : Cursor O n T)
    (current : step = s.next) (decreases : t.rank < s.rank) :
    potential (alternate step) t < potential step s := by
  unfold potential
  rw [ite_eq_left current]
  split <;> omega

/-- Twice the original rank plus one covers every adaptive branch.
Idle scheduling slots are physical padding and leave the live state alone. -/
theorem score_accept (fuel : ℕ) (step : Owner) (s : Cursor O n T)
    (v : EuclideanSpace ℂ (Joint Z Adv n R)) (covers : potential step s < fuel) :
    score Z Adv M pub fuel step s v = accept Z Adv M pub s v := by
  induction fuel generalizing step s v with
  | zero => omega
  | succ fuel ih =>
    by_cases idle : step ≠ s.next
    · rw [score.eq_def]
      dsimp only
      rw [ite_eq_left idle]
      exact ih _ s v (by have h := potential_idle step s idle; omega)
    · have owner : s.next = step := (not_ne_iff.mp idle).symm
      rw [score.eq_def]
      dsimp only
      rw [ite_eq_right idle]
      cases step with
      | environment =>
        rw [accept_environment Z Adv M pub s v owner]
        by_cases exhausted : s.envLeft = 0
        · simp only [exhausted, ↓reduceIte]
        · simp only [exhausted, ↓reduceIte]
          apply Finset.sum_congr rfl
          intro o _
          cases next : envStep M s (EnvAction.decode (List.ofFn o)) with
          | done b => rfl
          | resume t =>
            have smaller := potential_active .environment s t owner.symm
              (envStep_rank M s _ owner exhausted next)
            simp only [alternate] at smaller
            exact ih .side t _ (by omega)
      | side =>
        rw [accept_side Z Adv M pub s v owner]
        by_cases exhausted : s.sideLeft = 0
        · simp only [exhausted, ↓reduceIte]
          let t := { s with next := .environment, mail := .inactive, sideLeft := 0 }
          have rank : t.rank < s.rank := by simp [t, Cursor.rank, owner]
          have smaller := potential_active .side s t owner.symm rank
          simp only [alternate] at smaller
          exact ih .environment t v (by omega)
        · simp only [exhausted, ↓reduceIte]
          apply Finset.sum_congr rfl
          intro o _
          have smaller := potential_active .side s _
            owner.symm (sideStep_rank M s (SideAction.decode (List.ofFn o)) owner exhausted)
          simp only [alternate] at smaller
          exact ih .environment _ _ (by omega)

/-- The exact initial decision replay admits a publicly fixed number of
alternating native outsider slots. -/
theorem score_start (s : Cursor O n T) (owner : s.next = .environment)
    (v : EuclideanSpace ℂ (Joint Z Adv n R)) :
    score Z Adv M pub (2*s.rank+1) .environment s v = accept Z Adv M pub s v := by
  apply score_accept
  simp [potential, owner]


section Cached

open NativeReplay NativeReplayScheduler NativeReplaySignature Turing.MultiTapeTM
open Cslib.Quantum

variable (I : Instance O) (A : I.Public n) (k a : I.K n)
variable (coin : Real.SenderTape (I.primitives n A))
variable (fallback : (I.primitives n A).Message)
variable {W : ℕ} (fit : O.addressWidth n + O.answerWidth n ≤ W)
variable (room : Room Z Adv n W)
variable (scratch : O.Address n) (decode : ∀ a, BitVec (O.answerWidth n) → O.Value n a)

@[expose] def slots (n : ℕ) : ℕ := 4 * Z.activations.eval n + 2 * Adv.activations.eval n + 1

theorem slots_polytime : ComputableInPolyTime (slots Z Adv) encUnary encUnary := by
  have z : ComputableInPolyTime Z.activations.eval encUnary encUnary := by unfold Budget.eval; fun_prop
  have a : ComputableInPolyTime Adv.activations.eval encUnary encUnary := by unfold Budget.eval; fun_prop
  unfold slots
  have c (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary := .const k
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (c 4) z)
      (ComputableInPolyTime.unary_mul' (c 2) a)) (c 1)

/-- One selected native activation, rather than one semantic gate layer, is
a fixed alternating slot after the trusted cache is ready. -/
theorem cached_exact (H : O.Table n) (v : World Z Adv (R := R) n)
    (faithful : ∀ a, decode a (sessionTable O n H a) = H a) :
    let _ := I.group n
    let cache := (preprocess (I.routines n A) k a coin).run H
    score Z Adv (cachedEndpoint I A cache k a coin fallback) (I.publicWord n ∅ A) (slots Z Adv n)
      .environment ((startCursor I A Z Adv).restore H) v =
      glueScore I A k a coin fallback fit Z Adv room scratch decode H v := by
  intro _
  dsimp only
  let c := (startCursor I A Z Adv).restore H
  have clock : slots Z Adv n = 2*c.rank+1 := by
    simp [slots, c, startCursor, Snapshot.restore, Cursor.rank]
    omega
  rw [clock]
  rw [score_start Z Adv _ _ c rfl v]
  rw [cachedEndpoint_eq I A k a coin fallback H]
  exact (glueScore_exact I A k a coin fallback fit Z Adv room scratch decode H v faithful).symm

end Cached

end EchoOT.HonestSimulation.Decision.Alternating
