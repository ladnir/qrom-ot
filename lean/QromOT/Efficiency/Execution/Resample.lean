import QromOT.Global.Authenticated.AbsorbSimulator
import CslibFrontier.Crypto.Game.CloseTo

/-! # One-time statistical cost of changing the private initialization tape

The two machines have the same transition on every state. No bound on the
number or timing of activations is needed to compare the resulting outputs. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
noncomputable section

namespace QromOT.BatchOT.Global.CertifiedResample
open Cslib Cslib.Probability Cslib.Quantum Cslib.Crypto
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal ENNReal

variable {O O' ι ι' κ : Type} {LI I : ι → Type} {LJ J : ι' → Type} {LK K : κ → Type}

def reinit (M : QMachine O LI I LJ J) (d : ProbComp M.State) : QMachine O LI I LJ J :=
  {M with init := d}

def InitShift (M N : QMachine O LI I LJ J) (ε : ℝ≥0) : Prop :=
  ∃ d : ProbComp M.State, N = reinit M d ∧ CloseTo M.init.eval d.eval ε

namespace InitShift

variable {M N : QMachine O LI I LJ J} {ε : ℝ≥0}

theorem refl (M : QMachine O LI I LJ J) (ε : ℝ≥0) : InitShift M M ε :=
  ⟨M.init,rfl,(CloseTo.refl _).mono bot_le⟩

theorem left (h : InitShift M N ε) (B : QMachine O' LK K LI I) :
    InitShift (M.comp B) (N.comp B) ε := by
  rcases h with ⟨d,rfl,h⟩
  refine ⟨((reinit M d).comp B).init,rfl,?_⟩
  simp only [QMachine.comp,reinit,ProbComp.eval_bind]
  exact CloseTo.bind_right _ fun _ _ => h.bind_left _

theorem right (h : InitShift M N ε) (B : QMachine O' LJ J LK K) :
    InitShift (B.comp M) (B.comp N) ε := by
  rcases h with ⟨d,rfl,h⟩
  refine ⟨(B.comp (reinit M d)).init,rfl,?_⟩
  simp only [QMachine.comp,reinit,ProbComp.eval_bind]
  exact h.bind_left _

theorem lifted (h : InitShift M N ε) (LX X : κ → Type) :
    InitShift (M.liftRight LX X) (N.liftRight LX X) ε := by
  rcases h with ⟨d,rfl,h⟩
  exact ⟨d,rfl,h⟩

theorem run [Wires O] {M N : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LJ J}
    (h : InitShift M N ε) {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W LJ J) α) (ρ : DeviceState (Wires.card W) Ref Unit) :
    CloseTo (M.run Z ρ) (N.run Z ρ) ε := by
  rcases h with ⟨d,rfl,h⟩
  rw [QMachine.run_eq_bind,QMachine.run_eq_bind]
  exact h.bind_left _

end InitShift

section GlobalPort

open Cslib.Crypto.Protocols.UC.GlobalPort
open AuthenticatedAbsorb

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}


variable [∀ k, Wires (O k)]
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B) O LP LN)
    (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun k => Inside (outside D owner C) (LG k))
      (Inside (outside D owner C) B) LP LA) (k : ℕ) (z : List Bool)

theorem real_shift (π' : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B)
    O LP LN) {ε : NNReal} (h : InitShift (π k C) (π' k C) ε) :
    Game.advantage (Quantum.GlobalPort.exec G π A C Z k z)
      (Quantum.GlobalPort.exec G π' A C Z k z) ≤ ε := by
  have hf : InitShift (front π C k) (front π' C k) ε := by
    obtain ⟨d,he,hd⟩ := h
    unfold front Quantum.GlobalPort.bindTarget
    dsimp only
    rw [he]
    exact ⟨d,rfl,hd⟩
  let Y := Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z
  exact Game.closeTo_iff_advantage_le.mp (((hf.right (outer A C k)).left (G k)).run (Y k z) (Y.init k z))


def reboot (draw : ∀ k C, ProbComp (A.machine k C).State) :
    Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA :=
  {A with machine := fun k C => reinit (A.machine k C) (draw k C)}

theorem simulator_shift (draw : ∀ k C, ProbComp (A.machine k C).State) {ε : NNReal}
    (h : CloseTo (A.machine k C).init.eval (draw k C).eval ε) :
    Game.advantage (Quantum.GlobalPort.exec G π A C Z k z)
      (Quantum.GlobalPort.exec G π (reboot A draw) C Z k z) ≤ ε := by
  have hf : InitShift (outer A C k) (outer (reboot A draw) C k) ε := ⟨draw k C,rfl,h⟩
  let Y := Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z
  exact Game.closeTo_iff_advantage_le.mp
    (((hf.left (front π C k)).left (G k)).run (Y k z) (Y.init k z))

end GlobalPort
end QromOT.BatchOT.Global.CertifiedResample
