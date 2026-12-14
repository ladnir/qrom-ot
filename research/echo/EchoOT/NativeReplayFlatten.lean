module

public import EchoOT.DomainQuery
import all EchoOT.DomainQuery

/-!
# A common measured schedule for adaptive instruction positions

At a fixed horizon, each history can select a different local operation or
oracle instruction. A clean scratch address and a uniform answer state
give every layer one coherent slot. For an idle query the scratch state
absorbs that call, preserving the live residual. Finite amendments to an
oracle can be implemented by choosing the fixed answer on overwritten
addresses from the classical state.
-/

public section

namespace EchoOT.NativeReplayFlatten

open Cslib.Quantum MeasuredQueries Hybrid

variable {A Z X S : Type} {w : ℕ}
variable [Fintype A] [Fintype Z] [Fintype X] [DecidableEq A]

/-- One logical instruction position with a uniform finite emission
alphabet. The classical state may choose a local gate, a query, a final
measurement, or padding. Certified native code supplies these operations. -/
structure Control (A Z X S : Type) (w : ℕ) [Fintype A] [Fintype Z] [Fintype X] where
  prepare : S → Registers A w Z →ₗᵢ[ℂ] Registers A w Z
  address : S → A → Option A
  fixed : S → A → BitVec w
  emit : Interaction.Activation X S (Basis A w Z)
  advance : S → X → S

/-- Chronological product of finite outcome alphabets. -/
@[expose] def History (X : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => History X k × X

instance historyFinite (k : ℕ) : Fintype (History X k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (History X k × X))

variable (P : Control A Z X S w) (s : S)

@[expose] def state : {k : ℕ} → History X k → S
  | 0, _ => s
  | _ + 1, (h,x) => P.advance (state h) x

/-- Logical branch semantics on the original live register. Each layer
uses the same latent oracle with its own explicitly routed address and
fixed-answer rule. -/
@[expose] noncomputable def residual (H : A → BitVec w) (ψ : Registers A w Z) :
    {k : ℕ} → History X k → Registers A w Z
  | 0, _ => ψ
  | _ + 1, (h,x) =>
    let t := state P s h
    let G := DomainQuery.table (P.address t) (P.fixed t) H
    ClassicalPort.residual x (P.emit t (queryGate G (P.prepare t (residual H ψ h))))

variable (dummy : A)

abbrev Work (A Z : Type) (w : ℕ) := DomainQuery.Logical A Z w

/-- A schedule common to every transcript. Each layer uses at most one
session query and emits its actual outcome in the fixed alphabet. -/
@[expose] noncomputable def flatten : (k : ℕ) → Schedule A w (Work A Z w) (History X k)
  | 0 => .start
  | k + 1 => .slot (flatten k)
      (fun h =>
        let t := state P s h
        (DomainQuery.route dummy (P.address t)).comp (DomainQuery.liftOp (P.prepare t)))
      (fun h =>
        let t := state P s h
        (DomainQuery.liftEmit (P.emit t)).comp (DomainQuery.finish dummy (P.address t) (P.fixed t)))

theorem flatten_queries (k : ℕ) : queries (flatten P s dummy k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change queries (flatten P s dummy k) + 1 = k + 1
    rw [ih]

/-- The common schedule preserves every workspace amplitude. The scratch
bus is restored after every instruction, also at zero-weight outcomes. -/
theorem flatten_branch_at (H : A → BitVec w) (c : ℂ) (ψ : Registers A w Z)
    (k : ℕ) (h : History X k) :
    branch H (DomainQuery.attach dummy c ψ) (flatten P s dummy k) h =
      DomainQuery.attach dummy c (residual P s H ψ h) := by
  induction k with
  | zero => cases h; rfl
  | succ k ih =>
    obtain ⟨h,o⟩ := h
    let t := state P s h
    let v := residual P s H ψ h
    change ClassicalPort.residual o
        (DomainQuery.liftEmit (P.emit t) (DomainQuery.finish dummy (P.address t) (P.fixed t)
          (queryGate H (DomainQuery.route dummy (P.address t)
            (DomainQuery.liftOp (P.prepare t)
              (branch H (DomainQuery.attach dummy c ψ) (flatten P s dummy k) h)))))) = _
    rw [ih h]
    change ClassicalPort.residual o
        (DomainQuery.liftEmit (P.emit t) (DomainQuery.finish dummy (P.address t) (P.fixed t)
          (queryGate H (DomainQuery.route dummy (P.address t)
            (DomainQuery.liftOp (P.prepare t) (DomainQuery.attach dummy c v)))))) = _
    rw [DomainQuery.lift_attach, DomainQuery.signal, DomainQuery.emit_attach]
    rfl

theorem flatten_branch_norm (H : A → BitVec w) (ψ : Registers A w Z) (k : ℕ)
    (h : History X k) :
    ‖branch H (DomainQuery.attach dummy (DomainQuery.scale w) ψ) (flatten P s dummy k) h‖ =
      ‖residual P s H ψ h‖ := by
  rw [flatten_branch_at, DomainQuery.norm_attach]

end EchoOT.NativeReplayFlatten
