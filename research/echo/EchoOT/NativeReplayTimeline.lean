module

public import EchoOT.NativeReplayFlatten
public import EchoOT.CircuitSchedule
import all EchoOT.InteractionReadout

/-!
# Flatten a bounded adaptive query timeline

The timeline contains local gates, coherent calls, measured commands and
terminal decisions. Idle layers have one fixed label and preserve memory.
A common history space retains every real measurement on its exact branch.
-/

public section

namespace EchoOT.NativeReplayTimeline

open Cslib.Quantum NativeReplayFlatten Hybrid MeasuredQueries Finset
open scoped BigOperators

variable {A Z X : Type} {w : ℕ} [Fintype A] [Fintype Z] [Fintype X]

inductive Script (A Z X : Type) (w : ℕ) [Fintype A] [Fintype Z] [Fintype X] (B : Type := Bool) : Type
  | terminal (result : B)
  | localStep (gate : Registers A w Z →ₗᵢ[ℂ] Registers A w Z) (next : Script A Z X w B)
  | oracle (address : A → Option A) (fixed : A → BitVec w) (next : Script A Z X w B)
  | observe (emit : Registers A w Z →ₗᵢ[ℂ] EuclideanSpace ℂ (X × Basis A w Z))
      (next : X → Script A Z X w B)

namespace Script

variable {B : Type}

@[expose] noncomputable def evaluate (H : A → BitVec w) (read : B → Registers A w Z → ℝ) :
    Script A Z X w B → Registers A w Z → ℝ
  | .terminal b, v => read b v
  | .localStep g next, v => next.evaluate H read (g v)
  | .oracle a fixed next, v => next.evaluate H read (queryGate (DomainQuery.table a fixed H) v)
  | .observe emit next, v => ∑ x, (next x).evaluate H read (ClassicalPort.residual x (emit v))

noncomputable abbrev score (H : A → BitVec w) (s : Script A Z X w) (v : Registers A w Z) : ℝ :=
  s.evaluate H (fun b u => if b then ‖u‖ ^ 2 else 0) v

@[expose] def within : Script A Z X w B → ℕ → Prop
  | .terminal _, _ => True
  | _, 0 => False
  | .localStep _ next, n+1 | .oracle _ _ next, n+1 => next.within n
  | .observe _ next, n+1 => ∀ x, (next x).within n

theorem within_mono (p : Script A Z X w B) {small large : ℕ}
    (fits : p.within small) (cap : small ≤ large) :
    p.within large := by
  induction p generalizing small large with
  | terminal => trivial
  | localStep g next ih | oracle a f next ih =>
    cases small <;> cases large <;> simp_all [within]
    exact ih fits cap
  | observe emit next ih =>
    cases small <;> cases large <;> simp_all [within]
    exact fun x => ih x (fits x) cap

@[expose] def bit : Script A Z X w → Bool
  | .terminal b => b
  | _ => false

@[expose] def result : Script A Z X w B → Option B
  | .terminal b => some b
  | _ => none

@[expose] def every (p : B → Prop) : Script A Z X w B → Prop
  | .terminal b => p b
  | .localStep _ next | .oracle _ _ next => every p next
  | .observe _ next => ∀ x, every p (next x)

theorem every_mono {p q : B → Prop} (script : Script A Z X w B)
    (h : script.every p) (imp : ∀ b, p b → q b) : script.every q := by
  induction script with
  | terminal b => exact imp b h
  | localStep _ _ ih | oracle _ _ _ ih => exact ih h
  | observe _ next ih => exact fun x => ih x (h x)

noncomputable def control (idle : X) : Control A Z X (Script A Z X w B) w where
  prepare
    | .localStep g _ => g
    | _ => LinearIsometry.id
  address
    | .oracle a _ _ => a
    | _ => fun _ => none
  fixed
    | .oracle _ fixed _ => fixed
    | _ => fun _ => 0
  emit
    | .observe e _ => e
    | _ => InteractionReadout.padOne idle
  advance
    | .terminal b, _ => .terminal b
    | .localStep _ next, _ | .oracle _ _ next, _ => next
    | .observe _ next, x => next x

theorem every_history (p : B → Prop) (script : Script A Z X w B) (idle : X)
    (holds : script.every p) {n : ℕ} (h : History X n) :
    (state (control idle) script h).every p := by
  induction n with
  | zero => exact holds
  | succ n ih =>
    obtain ⟨pre,last⟩ := h
    have valid := ih pre
    change ((control idle).advance (state (control idle) script pre) last).every p
    cases eq : state (control idle) script pre with
    | terminal | localStep | oracle => rw [eq] at valid; exact valid
    | observe => rw [eq] at valid; exact valid last

theorem every_result (p : B → Prop) (script : Script A Z X w B) (idle : X)
    (holds : script.every p) {n : ℕ} (h : History X n) (b : B)
    (out : (state (control idle) script h).result = some b) : p b := by
  have valid := every_history p script idle holds h
  generalize state (control idle) script h = t at valid out
  cases t with
  | terminal r => cases out; exact valid
  | localStep | oracle | observe => cases out

end Script

section Histories

variable {S : Type} (P : Control A Z X S w)

@[expose] def prepend (x : X) : (n : ℕ) → History X n → History X (n+1)
  | 0, () => ((),x)
  | n+1, (h,y) => (prepend x n h,y)

@[expose] def front : (n : ℕ) → History X (n+1) ≃ X × History X n
  | 0 => Equiv.prodComm _ _
  | n+1 => ((front n).prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc _ _ _)

omit [Fintype X] in
theorem front_symm (n : ℕ) (x : X) (h : History X n) :
    (front n).symm (x,h) = prepend x n h := by
  induction n with
  | zero => cases h; rfl
  | succ n ih => obtain ⟨j,y⟩ := h; exact Prod.ext (ih j) rfl

theorem state_prepend (s : S) (n : ℕ) (x : X) (h : History X n) :
    state P s (prepend x n h) = state P (P.advance s x) h := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨j,y⟩ := h
    change P.advance (state P s (prepend x n j)) y = P.advance (state P (P.advance s x) j) y
    rw [ih]

noncomputable def first (H : A → BitVec w) (s : S) (x : X) (v : Registers A w Z) :
    Registers A w Z :=
  ClassicalPort.residual x (P.emit s (queryGate (DomainQuery.table (P.address s) (P.fixed s) H)
    (P.prepare s v)))

theorem residual_prepend (H : A → BitVec w) (s : S) (n : ℕ) (x : X) (h : History X n)
    (v : Registers A w Z) :
    residual P s H v (prepend x n h) = residual P (P.advance s x) H (first P H s x v) h := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨j,y⟩ := h
    simp only [prepend, NativeReplayFlatten.residual, state_prepend, ih]

noncomputable def scoreAt (H : A → BitVec w) (test : S → Registers A w Z → ℝ) :
    ℕ → S → Registers A w Z → ℝ
  | 0, s, v => test s v
  | n+1, s, v => ∑ x, scoreAt H test n (P.advance s x) (first P H s x v)

theorem scoreAt_sum (H : A → BitVec w) (test : S → Registers A w Z → ℝ) (n : ℕ)
    (s : S) (v : Registers A w Z) :
    scoreAt P H test n s v = ∑ h : History X n, test (state P s h) (residual P s H v h) := by
  induction n generalizing s v with
  | zero => change test s v = ∑ _ : Unit, test s v; simp
  | succ n ih =>
    unfold scoreAt
    simp only [ih]
    calc
      _ = ∑ p : X × History X n,
          test (state P (P.advance s p.1) p.2) (residual P (P.advance s p.1) H (first P H s p.1 v) p.2) :=
        (Fintype.sum_prod_type _).symm
      _ = _ := by
        apply Fintype.sum_equiv (front n).symm _ _
        intro ⟨x,h⟩
        rw [front_symm, state_prepend, residual_prepend]

end Histories

theorem Script.result_some (script : Script A Z X w B) (idle : X) (budget : ℕ)
    (covers : script.within budget) (h : History X budget) :
    ∃ b, (state (Script.control idle) script h).result = some b := by
  induction budget generalizing script with
  | zero =>
    cases script with
    | terminal b => exact ⟨b,rfl⟩
    | localStep | oracle | observe => simp [Script.within] at covers
  | succ n ih =>
    let x := ((front n) h).1
    let r := ((front n) h).2
    have hp : prepend x n r = h := by
      rw [← front_symm]
      exact (front n).symm_apply_apply h
    rw [← hp, state_prepend]
    apply ih
    cases script with
    | terminal => trivial
    | localStep | oracle => exact covers
    | observe => exact covers x

private theorem query_zero (v : Registers A w Z) :
    queryGate (fun _ : A => (0 : BitVec w)) v = v := by
  ext ⟨⟨a,y⟩,z⟩
  simp [CircuitSchedule.query_apply]

omit [Fintype A] in
private theorem idle_table (H : A → BitVec w) :
    DomainQuery.table (fun _ => none) (fun _ : A => 0) H = fun _ => 0 := rfl

private theorem scoreAt_zero (P : Control A Z X S w) (H : A → BitVec w)
    (test : S → Registers A w Z → ℝ) (zero : ∀ s, test s 0 = 0) (n : ℕ) (s : S) :
    scoreAt P H test n s 0 = 0 := by
  induction n generalizing s with
  | zero => exact zero s
  | succ n ih => simp [scoreAt, first, ih]

open scoped Classical in
private theorem idle_residual (idle x : X) (v : Registers A w Z) :
    ClassicalPort.residual x (InteractionReadout.padOne idle v) =
      if x = idle then v else 0 := by
  classical
  ext z
  by_cases same : x = idle <;> simp [InteractionReadout.padOne, same]

variable (idle : X) (H : A → BitVec w) {B : Type}

theorem Script.evaluateAt_eq (read : B → Registers A w Z → ℝ) (zero : ∀ b, read b 0 = 0)
    (script : Script A Z X w B) (budget : ℕ) (covers : script.within budget) (ψ : Registers A w Z) :
    scoreAt (Script.control idle) H (fun s v => (s.result.map (fun b => read b v)).getD 0)
      budget script ψ = script.evaluate H read ψ := by
  classical
  induction budget generalizing script ψ with
  | zero =>
    cases script with
    | terminal b => rfl
    | localStep | oracle | observe => simp [Script.within] at covers
  | succ n ih =>
    have dropZeros (s : Script A Z X w B) (v : Registers A w Z) :
        (∑ x : X, scoreAt (Script.control idle) H
          (fun s v => (s.result.map (fun b => read b v)).getD 0) n s (if x = idle then v else 0)) =
        scoreAt (Script.control idle) H
          (fun s v => (s.result.map (fun b => read b v)).getD 0) n s v := by
      rw [sum_eq_single idle]
      · simp
      · intro x _ hx
        rw [ite_eq_right hx, scoreAt_zero]
        intro u
        cases u <;> simp [Script.result, zero]
      · simp
    cases script with
    | terminal b =>
      simp only [scoreAt, first, Script.control, idle_table, LinearIsometry.id_apply, query_zero,
        idle_residual]
      exact (dropZeros (.terminal b) ψ).trans (ih (.terminal b) trivial ψ)
    | localStep g next =>
      simp only [scoreAt, first, Script.control, idle_table, query_zero, idle_residual]
      exact (dropZeros next (g ψ)).trans (ih next covers _)
    | oracle a f next =>
      simp only [scoreAt, first, Script.control, LinearIsometry.id_apply, idle_residual]
      exact (dropZeros next (queryGate (DomainQuery.table a f H) ψ)).trans (ih next covers _)
    | observe emit next =>
      simp only [scoreAt, first, Script.control, idle_table, LinearIsometry.id_apply,
        query_zero, Script.evaluate]
      exact sum_congr rfl fun x _ => ih (next x) (covers x) _

variable [DecidableEq A]

/-- Run every adaptive branch in one schedule at a common horizon.
The workspace and measured command history are both retained. -/
noncomputable def Script.schedule (script : Script A Z X w B) (dummy : A) (budget : ℕ) :
    Schedule A w (Work A Z w) (History X budget) :=
  flatten (Script.control idle) script dummy budget

theorem Script.schedule_queries (script : Script A Z X w B) (dummy : A) (budget : ℕ) :
    queries (script.schedule idle dummy budget) = budget :=
  flatten_queries _ script dummy budget

omit [DecidableEq A] in
theorem Script.schedule_evaluate (script : Script A Z X w B) (budget : ℕ)
    (covers : script.within budget) (read : B → Registers A w Z → ℝ) (zero : ∀ b, read b 0 = 0)
    (ψ : Registers A w Z) :
    script.evaluate H read ψ =
      ∑ h : History X budget, ((state (Script.control idle) script h).result.map
        (fun b => read b (NativeReplayFlatten.residual (Script.control idle) script H ψ h))).getD 0 := by
  rw [← Script.evaluateAt_eq idle H read zero script budget covers ψ, scoreAt_sum]

open scoped Classical in
theorem Script.schedule_weight (script : Script A Z X w B) (dummy : A) (budget : ℕ)
    (covers : script.within budget) (read : B → ℝ) (ψ : Registers A w Z) :
    script.evaluate H (fun b v => read b * ‖v‖ ^ 2) ψ =
      ∑ h : History X budget, (((state (Script.control idle) script h).result.map read).getD 0) *
        ‖branch H (DomainQuery.attach dummy (DomainQuery.scale w) ψ) (script.schedule idle dummy budget) h‖ ^ 2 := by
  rw [Script.schedule_evaluate idle H script budget covers _ (by simp) ψ]
  apply sum_congr rfl
  intro h _
  rw [Script.schedule, flatten_branch_norm]
  cases (state (Script.control idle) script h).result <;> simp

open scoped Classical in
theorem Script.schedule_accept (script : Script A Z X w) (dummy : A) (budget : ℕ) (covers : script.within budget)
    (ψ : Registers A w Z) :
    script.score H ψ =
      ∑ h : History X budget, if (state (Script.control idle) script h).bit then
        ‖branch H (DomainQuery.attach dummy (DomainQuery.scale w) ψ) (script.schedule idle dummy budget) h‖ ^ 2
      else 0 := by
  unfold score
  rw [Script.schedule_evaluate idle H script budget covers _ (by intro b; cases b <;> simp)]
  apply sum_congr rfl
  intro h _
  rw [Script.schedule, flatten_branch_norm]
  cases (state (Script.control idle) script h) with
  | terminal b => simp [Script.result, Script.bit]; rfl
  | localStep | oracle | observe => simp [Script.result, Script.bit]

end EchoOT.NativeReplayTimeline
