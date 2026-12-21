module

public import QromOT.Global.Authenticated.Absorb
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy

/-!
# Absorption within a typed outside scope

The joint caller can run against a dummy with the same outside access as the original
environment. The adversary's origins embed in that scope without changing any stamp.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

export Quantum.GlobalPort (compSim dummy exec_compSim exec_eq_dummy exec_pair_eq_dummy)

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
variable {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

variable (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)

/-- The joint caller, carrying its setup origins as members of the original outside scope. -/
abbrev scopedJoint := Quantum.GlobalPort.absorbAdversary A

/-- Absorbing before stamping gives the same program as stamping independently before
absorption. This preserves direct foreign writes with arbitrary adaptive continuations. -/
theorem bindEnv_scopedJoint (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (scopedJoint A C Z) κ z =
      joint A C Z κ z :=
  Quantum.GlobalPort.bindEnv_absorbAdversary A C Z κ z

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

end QromOT.BatchOT.Global.AuthenticatedAbsorb
