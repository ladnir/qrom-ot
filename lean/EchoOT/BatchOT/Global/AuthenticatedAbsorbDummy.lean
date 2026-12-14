module

public import EchoOT.BatchOT.Global.AuthenticatedAbsorbSimulator
-- Use the underlying forwarding-run lemma for the authenticated wrapper.
import all CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary

/-! # Authenticated real execution against the forwarding adversary -/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- Forward the routed network on its original wires. The dummy has no setup behavior of its own. -/
def dummy (D : Set I) (owner : I → Option (Fin n)) (LG : ℕ → Q → Type) (B : Q → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NQ → Type) :
    Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      LG B LP LN (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg _ := Empty
  machine κ C := {
    State := Unit
    init := pure ()
    handle q := StateT.lift (ProbOracleComp.query (spec := QPorts
      (Empty ⊕ Sum.elim (LP κ) (LN κ) q)
      (Sum.elim (Sum.elim (LP κ) (LN κ)) (Inside (access D owner C) (LG κ)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (access D owner C) B))
      (.inr ⟨.inl q, Function.Embedding.inr⟩)) }

private theorem outer_dummy (κ : ℕ) (C : Finset (Fin n)) :
    outer (dummy D owner LG B LP LN (Out := Out) (NR := NR)) C κ =
      QMachine.forward (Sum.elim (Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ))) (Stamped I (LG κ)))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Stamped I B) := by
  refine congrArg (QMachine.mk Unit (pure ())) (funext fun q => ?_)
  funext s
  rcases q with (p | j) | g
  · rfl
  · simp only [dummy, Quantum.GlobalPort.routeAccess, StateT.run, StateT.lift]
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rfl
  · rfl

/-- The native real dummy exposes precisely the routed endpoint and the same live setup. -/
theorem exec_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B)
      LP (fun κ => Sum.elim (LP κ) (LN κ))) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G π (dummy D owner LG B LP LN) C Z κ z =
      ((front π C κ).comp (G κ)).run
        (Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) (Z.init κ z) := by
  let Y := Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z
  change (((outer (dummy D owner LG B LP LN) C κ).comp (front π C κ)).comp (G κ)).run
    (Y κ z) (Y.init κ z) = _
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  rw [outer_dummy]
  exact QMachine.forward_run _ _ _

/-- Real native execution with an arbitrary scoped adversary equals native execution with the
forwarding adversary against the linked outside caller. -/
theorem exec_eq_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G π A C Z κ z =
      Quantum.GlobalPort.exec G π (dummy D owner LG B LP LN) C (scopedJoint A C Z) κ z := by
  rw [exec_dummy, bindEnv_scopedJoint A C Z]
  exact exec_eq G π A C Z κ z

/-- The two native experiments for an arbitrary adversary are the real dummy and core simulator
experiments for one scoped caller. The caller carries exactly the environment's original advice,
with the adversary's private wires appended at zero. The attached simulator is fixed before the
environment, its input, and its advice. -/
theorem exec_pair_eq_dummy {IQ IR : Type} {OI : ℕ → Type} {LI : ℕ → IQ → Type}
    [∀ κ, Wires (O κ)] [∀ κ, Wires (OI κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) OI LP LI)
    (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (S : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
      (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    (Quantum.GlobalPort.exec G π A C Z κ z,
      Quantum.GlobalPort.exec G φ (compSim A S) C Z κ z) =
    (Quantum.GlobalPort.exec G π (dummy D owner LG B LP LN) C (scopedJoint A C Z) κ z,
      Quantum.GlobalPort.exec G φ S C (scopedJoint A C Z) κ z) :=
  Prod.ext (exec_eq_dummy G π A C Z κ z) (exec_compSim A S G φ C Z κ z)

end EchoOT.BatchOT.Global.AuthenticatedAbsorb
