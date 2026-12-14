module

public import EchoOT.BatchOT.Global.AuthenticatedAbsorb
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Absorption within a typed outside scope

The joint caller can run against a dummy with the same outside access as the original
environment. The adversary's origins embed in that scope without changing any stamp.
-/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q J V : Type} {B L : Q → Type} {R K : J → Type}
  {n : ℕ} {D : Set I} {owner : I → Option (Fin n)} {C : Finset (Fin n)}

/-- The outside caller can invoke every origin available to the adversary. -/
theorem access_subset : access D owner C ⊆ outside D owner C := by
  rintro (_ | _ | i) h
  · exact False.elim h
  · trivial
  · exact fun _ => h.2

/-- Lift a permitted adversary origin to the joint caller's scope. Local operations and
wire embeddings stay the same. -/
def widenCall :
    (q : QOp V ⊕ (Σ j : J ⊕ (access D owner C × Q), Sum.elim K (Inside (access D owner C) L) j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim K (Inside (outside D owner C) L))
        (R ⊕ₒ Inside (outside D owner C) B))
        ((QPorts V (Sum.elim K (Inside (access D owner C) L)) (R ⊕ₒ Inside (access D owner C) B)) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim K (Inside (outside D owner C) L))
      (R ⊕ₒ Inside (outside D owner C) B)) (.inl op)
  | .inr ⟨.inl j, e⟩ =>
      ProbOracleComp.query (spec := QPorts V (Sum.elim K (Inside (outside D owner C) L))
        (R ⊕ₒ Inside (outside D owner C) B)) (.inr ⟨.inl j, e⟩)
  | .inr ⟨.inr (r, q), e⟩ =>
      ProbOracleComp.query (spec := QPorts V (Sum.elim K (Inside (outside D owner C) L))
        (R ⊕ₒ Inside (outside D owner C) B))
        (.inr ⟨.inr (Set.inclusion access_subset r, q), e⟩)

variable {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

variable (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)

/-- Lift the adversary after moving each of its setup origins into the outside scope. -/
abbrev scopedOuter (C : Finset (Fin n)) (κ : ℕ) :=
  let M := A.machine κ C
  let N : QMachine (A.Reg κ)
      (Sum.elim (Sum.elim (LP κ) (LN κ)) (Inside (outside D owner C) (LG κ)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (outside D owner C) B)
      (LA κ) (netSpec AQ AR) := {
        State := M.State
        init := M.init
        handle q s := ProbOracleComp.simulate (widenCall (D := D) (owner := owner) (C := C))
          ((M.handle q).run s) }
  N.gLiftAdversary (LP := LP κ) (In := In) (Out := Out)

/-- The joint caller, carrying its setup origins as members of the original outside scope. -/
def scopedJoint (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) :
    QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP
      (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  prog κ z := ((scopedOuter A C κ).host (Z.Reg κ)).link (Z κ z)
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))

/-- Absorbing before stamping gives the same program as stamping independently before
absorption. This preserves direct foreign writes with arbitrary adaptive continuations. -/
theorem bindEnv_scopedJoint (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (scopedJoint A C Z) κ z =
      joint A C Z κ z := by
  let p := outside D owner C
  change ProbOracleComp.simulate (Quantum.GlobalPort.stamp p)
      (((scopedOuter A C κ).host (Z.Reg κ)).link (Z κ z)) =
    ((outer A C κ).host (Z.Reg κ)).link
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp p) (Z κ z))
  symm
  refine Machine.link_simulate_left ((outer A C κ).host (Z.Reg κ))
    ((scopedOuter A C κ).host (Z.Reg κ)) id (Quantum.GlobalPort.stamp p)
    (Quantum.GlobalPort.stamp p) (id_map _).symm ?_ (Z κ z)
  have map_id {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (x : F (β × σ)) :
      Prod.map id id <$> x = x := by simp
  rintro (op | ⟨(a | q) | g, e⟩) s
  · erw [map_id, Quantum.GlobalPort.stamp, Machine.runFrom_query, QMachine.host_handle_inl,
      QMachine.host_handle_inl, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [map_id, Quantum.GlobalPort.stamp, Machine.runFrom_query, QMachine.host_handle_inr,
      QMachine.host_handle_inr, QMachine.gLiftAdversary_handle_party,
      QMachine.gLiftAdversary_handle_party, ProbOracleComp.simulate_map]
  · erw [map_id, Quantum.GlobalPort.stamp, Machine.runFrom_query, QMachine.host_handle_inr,
      QMachine.host_handle_inr, QMachine.gLiftAdversary_handle_adv,
      QMachine.gLiftAdversary_handle_adv]
    simp only [outer, scopedOuter, Quantum.GlobalPort.routeAccess, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate,
      ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate,
      ProbOracleComp.simulate_simulate]
    apply congrArg (fun f => ProbOracleComp.simulate f (((A.machine κ C).handle q).run s))
    funext i
    rcases i with op' | ⟨j | g', e'⟩ <;>
      simp [Quantum.GlobalPort.stamp, widenCall, liftNetImportsWithG, wireMap, install]
  · erw [map_id, Quantum.GlobalPort.stamp, Machine.runFrom_query, QMachine.host_handle_inr,
      QMachine.host_handle_inr, QMachine.gLiftAdversary_handle_setup,
      QMachine.gLiftAdversary_handle_setup, ProbOracleComp.simulate_map]

/-- Every setup call of the stamped joint caller is authorized even after arbitrary replies. -/
theorem joint_scoped (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (fun q => match q with
      | .inr ⟨.inr r, _⟩ => r.1 ∈ outside D owner C
      | _ => True) (joint A C Z κ z) := by
  rw [← bindEnv_scopedJoint A C Z κ z]
  simp only [Quantum.GlobalPort.bindEnv]
  refine ProbOracleComp.QueriesSatisfy.mono (Quantum.GlobalPort.stamp_scoped (L := LG κ) (B := B)
      (R := execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))
      (K := Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ))) (outside D owner C) (scopedJoint A C Z κ z)) ?_
  rintro (op | ⟨j | r, e⟩) h <;> exact h

end EchoOT.BatchOT.Global.AuthenticatedAbsorb
