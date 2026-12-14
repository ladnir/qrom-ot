import QromOT.Efficiency.Execution.RealInner

/-! # Lowering the authenticated target in the native experiment -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedRealExec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open CertifiedSimLowerRun CertifiedSimLowerEq

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {O : ℕ → Type}

def lowerProtocol (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k))
    (Inside D B) O LP LN) :
    QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B) O LP LN :=
  fun k C => CertifiedSimLowerController.machine (π k C)

abbrev target (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k))
    (Inside D B) O LP LN) (C : Finset (Fin n)) (k : ℕ) :=
  (((Quantum.GlobalPort.bindTarget π) k C).routeCorrupt C).shareRight

theorem target_equiv (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k))
    (Inside D B) O LP LN) (C : Finset (Fin n)) (k : ℕ) :
    Equivalent (target π C k) (target (lowerProtocol π) C k).handle := by
  let B₁ := Quantum.GlobalPort.bindTarget π k C
  let B₂ := Quantum.GlobalPort.bindTarget (lowerProtocol π) k C
  have hB : Equivalent B₁ B₂.handle := by
    intro q s τ h hp t
    exact runWith_relabel_replace (Quantum.GlobalPort.component D) h
      (Function.Embedding.refl _) (fun _ => rfl) hp _ t
  rintro ((⟨i,x⟩ | (⟨i,x⟩ | x)) | g) s τ h hp t
  · change _ = ProbOracleComp.runWith h (((B₁.routeCorrupt C).shareRight.handle (.inl (.inl (i,x)))).run s) t
    by_cases hi : i ∈ C
    · simp only [target, QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inl_of_mem _ _ hi]
    · simp only [target, QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inl_of_notMem _ _ hi]
      exact hB (.inl (i,x)) s h hp t
  · by_cases hi : i ∈ C
    · simp only [target, QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi,
        StateT.run_map, ProbOracleComp.runWith_map]
      rw [hB (.inl (i,x)) s h hp t]
    · simp only [target, QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
  · simp only [target, QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr,
      StateT.run_map, ProbOracleComp.runWith_map]
    rw [hB (.inr x) s h hp t]
  · rfl

/-- Lowering only the protocol's device instructions preserves the actual
authenticated global execution with arbitrary setup, adversary and environment. -/
theorem exec_eq [∀ k, Wires (O k)]
    (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B) O LP LN)
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun k => Inside (outside D owner C) (LG k))
      (Inside (outside D owner C) B) LP LA) (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G (lowerProtocol π) A C Z k z =
      Quantum.GlobalPort.exec G π A C Z k z := by
  unfold Quantum.GlobalPort.exec qgExec qgExecMachine
  let A₀ := ((Quantum.GlobalPort.routeAccess A) k C).gLiftAdversary (LP := LP k) (In := In) (Out := Out)
  let T := A₀.comp (target π C k)
  have hT : Equivalent T (A₀.comp (target (lowerProtocol π) C k)).handle :=
    CertifiedRealInner.comp_left A₀ (target π C k) _ (target_equiv π C k)
  have hG : Equivalent (T.comp (G k))
      (((A₀.comp (target (lowerProtocol π) C k))).comp (G k)).handle :=
    comp_right T _ hT (G k)
  exact run_eq (T.comp (G k)) _ hG _ _

end QromOT.BatchOT.Global.CertifiedRealExec
