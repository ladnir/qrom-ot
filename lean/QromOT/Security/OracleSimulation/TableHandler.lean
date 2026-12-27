/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.AdaptivePair
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-! # Table access by OT handlers

The machine keeps the sampled table in its private state. Its raw return value therefore
depends on the table, even when the caller's output is constant on every branch.
Track this postcondition before placing a handler on the joint wires. Once the table
has been projected away, `TableLocal.queryGate` gives upstream locality directly.
-/

public section

namespace QromOT.BatchOT

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum OracleHistory

section Gates

variable {X : Type} [Fintype X] {Val : X → Type}

variable (Val) in
/-- Charge a query on its own wires and track the family of return values at each leaf.
A classical read branches on the selected entry and consumes one call. -/
inductive GatesTableLocal {W β : Type} (P : (Table Val → β) → Prop) :
    ℕ → (Table Val → ProbOracleComp (ClosedPorts W) β) → Prop
  /-- The programs return at once, with a family of values that satisfies `P`. -/
  | ret {q : ℕ} (b : Table Val → β) (h : P b) :
      GatesTableLocal P q fun T => PFunctor.FreeM.pure (b T)
  /-- A larger budget also suffices. -/
  | mono {q q' : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (hq : q ≤ q')
      (h : GatesTableLocal P q Y) : GatesTableLocal P q' Y
  /-- A uniform sample of `Fin (k + 1)`, the same for every table. -/
  | sample {q : ℕ} (k : ℕ) (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ i, GatesTableLocal P q fun T => cont T i) :
      GatesTableLocal P q fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)
  /-- A measurement of the wires `w`, the same for every table. -/
  | measure {q k : ℕ} (w : Fin k ↪ W)
      (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ x, GatesTableLocal P q fun T => cont T x) :
      GatesTableLocal P q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T)
  /-- A unitary `U` on the wires `w`, the same for every table. -/
  | same {q k : ℕ} (w : Fin k ↪ W) (U : Gate k)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts W) β)
      (h : GatesTableLocal P q fun T => cont T ()) :
      GatesTableLocal P q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T)
  /-- Charge one call for a gate whose action is local on its own wires. -/
  | query {q k : ℕ} (w : Fin k ↪ W) (U : Table Val → Gate k)
      (A : Option X → Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
      (hU : IsLocalKraus (fun (_ : Unit) T => (U T : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) A)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts W) β)
      (h : GatesTableLocal P q fun T => cont T ()) :
      GatesTableLocal P (q + 1) fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩)) (cont T)
  /-- A classical read of the table at `x`, of cost 1. -/
  | read {q : ℕ} (x : X) (cont : Val x → Table Val → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ v, GatesTableLocal P q (cont v)) : GatesTableLocal P (q + 1) fun T => cont (T x) T

namespace GatesTableLocal

variable {W W' β γ : Type}

/-- Add the two budgets when every permitted return value enables the continuation. -/
theorem bind {P : (Table Val → β) → Prop} {P' : (Table Val → γ) → Prop} {q₁ q₂ : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q₁ Y)
    {g : Table Val → β → ProbOracleComp (ClosedPorts W) γ}
    (hg : ∀ b, P b → GatesTableLocal Val P' q₂ fun T => g T (b T)) :
    GatesTableLocal Val P' (q₁ + q₂) fun T => Y T >>= g T := by
  induction h with
  | ret b h => exact .mono (Nat.le_add_left q₂ _) (hg b h)
  | mono hq _ ih => exact .mono (Nat.add_le_add_right hq q₂) ih
  | sample k cont _ ih => exact .sample k (fun T i => cont T i >>= g T) ih
  | measure w cont _ ih => exact .measure w (fun T x => cont T x >>= g T) ih
  | same w U cont _ ih => exact .same w U (fun T x => cont T x >>= g T) ih
  | query w U A hU cont _ ih =>
    rw [Nat.add_right_comm]
    exact .query w U A hU (fun T x => cont T x >>= g T) ih
  | read x cont _ ih =>
    rw [Nat.add_right_comm]
    exact .read x (fun v T => cont v T >>= g T) ih

/-- **Postprocessing** the results with one function. -/
theorem map {P : (Table Val → β) → Prop} {P' : (Table Val → γ) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y) (f : β → γ)
    (hf : ∀ b, P b → P' fun T => f (b T)) :
    GatesTableLocal Val P' q fun T => f <$> Y T := by
  have hmap : (fun T => f <$> Y T) = fun T => Y T >>= fun a => pure (f a) :=
    funext fun T => map_eq_bind_pure_comp _ f (Y T)
  rw [hmap, ← Nat.add_zero q]
  exact h.bind fun b hb => .ret _ (hf b hb)

/-- Wire renaming keeps the gate projectors, budget and postcondition. -/
theorem simulate_wireMap {P : (Table Val → β) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y)
    (f : W ↪ W') :
    GatesTableLocal Val P q fun T => ProbOracleComp.simulate (wireMap f) (Y T) := by
  induction h with
  | ret b h => exact .ret b h
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih =>
    simp only [simulate_wireMap_sample]
    exact .sample k _ ih
  | measure w cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .measure (w.trans f) _ ih
  | same w U cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .same (w.trans f) U _ ih
  | query w U A hU cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .query (w.trans f) U A hU _ ih
  | read x cont _ ih =>
    exact .read x (fun v T => ProbOracleComp.simulate (wireMap f) (cont v T)) ih

/-- Forget a postcondition once it forces each leaf to be constant across tables. -/
theorem toTableLocal [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {P : (Table Val → β) → Prop} {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts W) β}
    (h : GatesTableLocal Val P q Y) (hP : ∀ b, P b → ∃ a, ∀ T, b T = a) :
    TableLocal Ref q Y := by
  induction h with
  | ret b h =>
    obtain ⟨a, ha⟩ := hP b h
    have hb : (fun T => (PFunctor.FreeM.pure (b T) : ProbOracleComp (ClosedPorts W) β)) =
        fun _ => PFunctor.FreeM.pure a := funext fun T => by rw [ha T]
    rw [hb]
    exact .pure a
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w cont _ ih => exact .measure w cont ih
  | same w U cont _ ih => exact .same w U cont ih
  | query w U A hU cont _ ih => exact .queryGate w U hU ih
  | read x cont _ ih => exact .read x cont ih

/-- A final map fixing each possible return value preserves the program. -/
theorem map_eq_self {P : (Table Val → β) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y)
    (T : Table Val) (f : β → β) (hf : ∀ b, P b → f (b T) = b T) :
    f <$> Y T = Y T := by
  induction h with
  | ret b h => exact congrArg (PFunctor.FreeM.pure) (hf b h)
  | mono _ _ ih => exact ih
  | sample k cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext ih)
  | measure w cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext ih)
  | same w U cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih)
  | query w U A hU cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih)
  | read x cont _ ih => exact ih (T x)

end GatesTableLocal

end Gates

section Machine

open QMachine (host_runFrom_sample_bind host_runFrom_op_bind host_runFrom_port_bind)

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]

variable {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}

/-- The handler samples a uniform table independently of the auxiliary state.
Each activation preserves this table and uses at most the declared number of queries
and reads. At each leaf the reply and the next auxiliary state are constant across tables. -/
structure HandlerTableLocal
    [∀ x, Nonempty (Val x)]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp) (Rest : Type)
    (e : M.State ≃ Table Val × Rest) (μ : PMF Rest) (cost : ιE → ℕ) : Prop where
  init : M.init.eval =
    (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind fun T => μ.map fun r => e.symm (T, r)
  handle : ∀ (q : ιE) (r : Rest),
    GatesTableLocal Val (fun b => ∃ y r', ∀ T, b T = (y, e.symm (T, r'))) (cost q)
      fun T => (M.handle q).run (e.symm (T, r))

variable [∀ x, Nonempty (Val x)] {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ Table Val × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} {β : Type}

/-- A caller with budget `Q` keeps the table unchanged at every leaf. The caller
output and final auxiliary state can depend on earlier measurement and read outcomes. -/
theorem gatesTableLocal_runFrom
    (hM : HandlerTableLocal M Rest e μ cost) {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (r : Rest) :
    GatesTableLocal Val (fun b => ∃ y r', ∀ T, b T = (y, e.symm (T, r'))) Q
      fun T => (M.host WZ).runFrom Z (e.symm (T, r)) := by
  induction hZ generalizing r with
  | pure a Q => exact .ret (fun T => (a, e.symm (T, r))) ⟨a, r, fun _ => rfl⟩
  | liftBind qq cont Q _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨q, l⟩)
    · have h := funext fun T => host_runFrom_sample_bind (M := M) k cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .sample k _ fun i => ih i r
    · have h := funext fun T =>
        host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .same (w.trans Function.Embedding.inl) U _ (ih () r)
    · have h := funext fun T => host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .measure (w.trans Function.Embedding.inl) _ fun x => ih x r
    · have h := funext fun T => host_runFrom_port_bind (M := M) q l cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      refine .mono (le_of_eq (Nat.add_comm _ _))
        (((hM.handle q r).simulate_wireMap (resolve l)).bind
          (g := fun _ x => (M.host WZ).runFrom (cont x.1) x.2) ?_)
      rintro b ⟨y, r', hb⟩
      have hc : (fun T => (M.host WZ).runFrom (cont (b T).1) (b T).2) =
          fun T => (M.host WZ).runFrom (cont y) (e.symm (T, r')) :=
        funext fun T => by rw [hb T]
      exact (congrArg (GatesTableLocal Val _ Q) hc).mpr (ih y r')

end Machine

end QromOT.BatchOT
