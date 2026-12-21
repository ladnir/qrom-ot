module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated

/-!
# Absorbing callers in the authenticated global execution

The environment and adversary are stamped under their respective permissions before linking.
The linked caller retains the adversary's state and the environment's original register. Linking
the routed endpoint as well gives a single program against the live, once-initialized setup.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- An authenticated adversary can use the routed network and its permitted setup origins. -/
abbrev Adv := Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA

/-- The environment controls the origins outside the reservation and the delegated origins. -/
abbrev Env (C : Finset (Fin n)) :=
  QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
    (Inside (outside D owner C) B) LP LA

/-- The already stamped adversary below the environment. The party and setup ports pass it. -/
abbrev outer (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
    (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (κ : ℕ) :=
  ((Quantum.GlobalPort.routeAccess A) κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)

/-- The stamped and corruption-routed endpoint, with direct setup calls passed to its imports. -/
abbrev front
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (κ : ℕ) :=
  (((Quantum.GlobalPort.bindTarget (D := D) (LG := LG) (B := B) π) κ C).routeCorrupt C).shareRight

/-- Link the original environment and adversary after stamping each at its own boundary. Their
setup calls in the resulting program keep the stamped origin and donated wires. -/
def joint (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
    (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (Z : Env (D := D) (owner := owner) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LA := LA) C) :
    QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Stamped I (LG κ)) (Stamped I B) LP (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  prog κ z := ((outer A C κ).host (Z.Reg κ)).link
    (Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z)
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))

/-- Native authenticated execution equals the run of the routed endpoint and setup against the
linked caller. The equality permits arbitrary continuation after each reply, including a write
from an authenticated foreign controller at any point in the execution. -/
theorem exec_eq [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (Z : Env (D := D) (owner := owner) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LA := LA) C) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G π A C Z κ z =
      ((front π C κ).comp (G κ)).run (joint A C Z κ z) ((joint A C Z).init κ z) :=
  (QMachine.run_comp_assoc (outer A C κ) (front π C κ) (G κ) _ _).trans
    (QMachine.run_comp _ _ _ _)

/-- Link the installed endpoint into the caller of the setup. Its reserved writes and the
surrounding caller's writes remain distinct requests to the same resource. -/
def setupProgram
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (Z : Env (D := D) (owner := owner) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LA := LA) C) (κ : ℕ) (z : List Bool) :
    ProbOracleComp (QPorts ((Z.Reg κ ⊕ A.Reg κ) ⊕ O κ) (Stamped I (LG κ)) (Stamped I B)) Bool :=
  ((front π C κ).host ((joint A C Z).Reg κ)).link (joint A C Z κ z)

/-- A single caller of the setup has the native execution law. Both private machine registers
are appended at zero, so the compound input contains exactly the original environment state. -/
theorem exec_eq_setup_run [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (Z : Env (D := D) (owner := owner) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LA := LA) C) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G π A C Z κ z = (G κ).run (setupProgram π A C Z κ z)
      (zeroExtend ((joint A C Z).init κ z) (Wires.card (O κ))) :=
  (exec_eq G π A C Z κ z).trans (QMachine.run_comp _ _ _ _)

end QromOT.BatchOT.Global.AuthenticatedAbsorb
