import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker

/-! # A coherent global query from session-local XOR queries

The routing circuit copies a port address into clean address wires and conditionally
swaps the public answer with a uniform plus register. One ordinary CSLib XOR query
and the inverse routing permutation return all workspace to its initial state.
The reference may be entangled with the entire public query. -/

namespace QromOT.BatchOT.Global.SessionRouting

open Cslib.Quantum Matrix
open scoped Kronecker

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Workspace (p a b : ℕ) := Word (p + b) × Word (a + b)

variable {a b p : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]

/-- The native layout's address prefix. -/
abbrev xorInput (z : Word (a + b)) : Word a := Cslib.BitString.fstBits z

/-- The native layout's response suffix. -/
abbrev xorOutput (z : Word (a + b)) : Word b := Cslib.BitString.sndBits z

@[simp] theorem xorInput_append (x : Word a) (y : Word b) :
    xorInput (Fin.append x y) = x := Cslib.BitString.fstBits_append x y

@[simp] theorem xorOutput_append (x : Word a) (y : Word b) :
    xorOutput (Fin.append x y) = y := Cslib.BitString.sndBits_append x y

@[simp] theorem append_xorInput_xorOutput (z : Word (a + b)) :
    Fin.append (xorInput z) (xorOutput z) = z := Cslib.BitString.append_fstBits_sndBits z

/-- The basis action of `xorPerm` written with the native port's two wire slices. -/
abbrev xorMap (f : Word a → Word b) (z : Word (a + b)) : Word (a + b) :=
  Fin.append (xorInput z) (xorOutput z + f (xorInput z))

theorem xorMap_involutive (f : Word a → Word b) : Function.Involutive (xorMap f) := by
  intro z
  simpa only [xorPerm_apply] using xorPerm_involutive f z

/-- A CSLib XOR port acting on the query, tensored with the identity on the reference. -/
noncomputable def query {n : ℕ} (f : Word n → Word b)
    (ψ : Word (n + b) × Ref → ℂ) : Word (n + b) × Ref → ℂ :=
  (((xorGate f : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ)

/-- Amplitudes after an XOR evaluation, with the external reference retained. -/
theorem query_apply {n : ℕ} (f : Word n → Word b)
    (ψ : Word (n + b) × Ref → ℂ) (z : Word (n + b)) (r : Ref) :
    query f ψ (z,r) = ψ (xorMap f z,r) := by
  rw [query, kronecker_one_mulVec_apply, mulVec, dotProduct]
  have h (i : Word (n+b)) : z = xorMap f i ↔ i = xorMap f z := by
    constructor <;> intro e
    · rw [e, xorMap_involutive f i]
    · rw [e, xorMap_involutive f z]
  simp [xorGate_apply, show ∀ i, xorPerm f i = xorMap f i from xorPerm_apply f, h]

/-- Address copy and controlled swap. This permutation uses only the public
address functions. In particular it has no access to either table. -/
def wiring (usePort : Word a → Bool) (address : Word a → Word p)
    (w : Workspace p a b) : Workspace p a b :=
  let x := xorInput w.2
  let s := xorInput w.1 + address x
  let t := xorOutput w.1
  let y := xorOutput w.2
  (Fin.append s (if usePort x then y else t),
   Fin.append x (if usePort x then t else y))

private theorem wiring_twice (c : Word a → Bool) (d : Word a → Word p) :
    Function.Involutive (wiring (b := b) c d) := by
  rintro ⟨u,v⟩
  cases h : c (xorInput v) <;>
    simp [wiring, h]

/-- Unitary basis permutation for the routing wires, with an untouched reference. -/
noncomputable def switch (c : Word a → Bool) (d : Word a → Word p)
    (ψ : Workspace p a b × Ref → ℂ) : Workspace p a b × Ref → ℂ :=
  ((((wiring_twice (b := b) c d).toPerm _).permMatrix ℂ ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ)

private theorem switch_apply (c : Word a → Bool) (d : Word a → Word p)
    (ψ : Workspace p a b × Ref → ℂ) (w : Workspace p a b) (r : Ref) :
    switch c d ψ (w,r) = ψ (wiring c d w,r) := by
  rw [switch, kronecker_one_mulVec_apply, permMatrix_mulVec]
  rfl

/-- One physical port query. Regrouping the remaining registers as its reference
leaves the public query and the external reference untouched. -/
noncomputable def port (f : Word p → Word b) (ψ : Workspace p a b × Ref → ℂ)
    (z : Workspace p a b × Ref) : ℂ :=
  query f (fun w => ψ ((w.1,w.2.1),w.2.2)) (z.1.1,z.1.2,z.2)

/-- Route one public query through an ordinary, unconditionally invoked XOR port. -/
noncomputable def routed (c : Word a → Bool) (d : Word a → Word p) (f : Word p → Word b)
    (ψ : Workspace p a b × Ref → ℂ) : Workspace p a b × Ref → ℂ :=
  switch c d (port f (switch c d ψ))

/-- Adjoin a zero port address and a normalized uniform plus state on its answer wires. -/
noncomputable def prepare (p : ℕ) (ψ : Word (a + b) × Ref → ℂ)
    (z : Workspace p a b × Ref) : ℂ :=
  if xorInput z.1.1 = 0 then
    ((Real.sqrt (2 ^ b))⁻¹ : ℝ) * ψ (z.1.2,z.2) else 0

/-- Exact single-port identity, including workspace restoration on both branches. -/
theorem routed_prepare (c : Word a → Bool) (d : Word a → Word p) (f : Word p → Word b)
    (ψ : Word (a + b) × Ref → ℂ) :
    routed c d f (prepare p ψ) =
      prepare p (query (fun x => if c x then f (d x) else 0) ψ) := by
  funext ⟨⟨u,v⟩,r⟩
  rw [routed, switch_apply, port, query_apply, switch_apply]
  by_cases hu : xorInput u = 0
  · cases hc : c (xorInput v) <;>
      simp [prepare, wiring, xorMap, hc, hu, query_apply]
  · simp [prepare, wiring, xorMap, hu]

/-- Direct public answer. An invalid address has a fixed zero answer. -/
def publicAnswer {Sid : Type*} [DecidableEq Sid] (target : Sid)
    (sid : Word a → Option Sid) (dt df : Word a → Word p)
    (ft ff : Word p → Word b) (x : Word a) : Word b :=
  match sid x with
  | none => 0
  | some s => if s = target then ft (dt x) else ff (df x)

/-- For arbitrary tables and an arbitrary joint input with a finite reference,
one target query and one foreign query implement the public session-indexed XOR
gate exactly. Both reuse the same ancilla, which is returned separately in its
initial state. The foreign address decoder may retain the entire SID. -/
theorem sessionRouting_withReference {Sid : Type*} [DecidableEq Sid] (target : Sid)
    (sid : Word a → Option Sid) (dt df : Word a → Word p)
    (ft ff : Word p → Word b) (ψ : Word (a + b) × Ref → ℂ) :
    routed (fun x => (sid x).isSome && decide (sid x ≠ some target)) df ff
      (routed (fun x => decide (sid x = some target)) dt ft (prepare p ψ)) =
      prepare p (query (publicAnswer target sid dt df ft ff) ψ) := by
  rw [routed_prepare, routed_prepare]
  apply congrArg (prepare (a := a) (b := b) (Ref := Ref) p)
  funext ⟨v,r⟩
  simp only [query_apply, xorMap, xorInput_append, xorOutput_append]
  cases hs : sid (xorInput v) with
  | none => simp [publicAnswer, hs]
  | some s =>
    by_cases h : s = target <;> simp [publicAnswer, hs, h]

end QromOT.BatchOT.Global.SessionRouting
