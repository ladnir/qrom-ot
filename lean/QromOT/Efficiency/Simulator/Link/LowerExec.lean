import QromOT.Efficiency.Simulator.Link.LowerEq

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerExec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open AuthenticatedAbsorb CertifiedSimLowerRun CertifiedSimLowerEq

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}
  {LI : ℕ → IQ → Type} {O : ℕ → Type}
  (S : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR
    (RoutedNetQ n In NQ) (RoutedNetR Out NR) LG B LP LI
    (fun k => Sum.elim (LP k) (LN k)))

def lowerScoped : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR
    (RoutedNetQ n In NQ) (RoutedNetR Out NR) LG B LP LI (fun k => Sum.elim (LP k) (LN k)) where
  Reg := S.Reg
  machine k C := CertifiedSimLowerController.machine (S.machine k C)

theorem outer_equiv (k : ℕ) (C : Finset (Fin n)) :
    Equivalent (outer S C k) (outer (lowerScoped S) C k).handle := by
  rintro ((p | q) | g) s τ h hp t
  · rw [QMachine.gLiftAdversary_handle_party, QMachine.gLiftAdversary_handle_party]
  · rw [QMachine.gLiftAdversary_handle_adv, QMachine.gLiftAdversary_handle_adv]
    change ProbOracleComp.runWith h (ProbOracleComp.simulate ?_ (ProbOracleComp.simulate ?_
      (((CertifiedSimLowerController.machine (S.machine k C)).handle q).run s))) t =
      ProbOracleComp.runWith h (ProbOracleComp.simulate ?_ (ProbOracleComp.simulate ?_
        (((S.machine k C).handle q).run s))) t
    rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    simp only [ProbOracleComp.runWith_simulate (program := ((S.machine k C).handle q).run s)]
    rw [ProbOracleComp.runWith_simulate]
    apply lower (S.machine k C) q s
    apply relabel_physical _ h (Function.Embedding.refl _) _ hp
    intro op
    simp only [Quantum.GlobalPort.onRight, ProbOracleComp.simulate_query]
    rfl
  · rw [QMachine.gLiftAdversary_handle_setup, QMachine.gLiftAdversary_handle_setup]

/-- The exact execution law holds with the same setup, target, and joint environment.
It includes A's own direct setup calls and an arbitrary input reference state. -/
theorem exec_eq [∀ k, Wires (O k)]
    (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n In Out IQ IR (fun k => Inside D (LG k)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun k => Inside (outside D owner C) (LG k))
      (Inside (outside D owner C) B) LP LA) (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G π (compSim A (lowerScoped S)) C Z k z =
      Quantum.GlobalPort.exec G π (compSim A S) C Z k z := by
  rw [AuthenticatedAbsorb.exec_compSim, AuthenticatedAbsorb.exec_compSim]
  unfold Quantum.GlobalPort.exec qgExec qgExecMachine
  let T := (outer S C k).comp (front π C k)
  have hT : Equivalent T ((outer (lowerScoped S) C k).comp (front π C k)).handle :=
    comp_right (outer S C k) _ (outer_equiv S k C) (front π C k)
  have hG : Equivalent (T.comp (G k))
      (((outer (lowerScoped S) C k).comp (front π C k)).comp (G k)).handle :=
    comp_right T _ hT (G k)
  exact run_eq (T.comp (G k)) _ hG _ _

end QromOT.BatchOT.Global.CertifiedSimLowerExec
