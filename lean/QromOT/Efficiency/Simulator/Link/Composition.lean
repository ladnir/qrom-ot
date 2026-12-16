import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential
import QromOT.Global.Authenticated.AbsorbSimulator
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls

/-! # Charging native simulator composition per port -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimComposition

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open OracleComp (IsCostBounded IsCostBoundedPot)

section Weighted

variable {OA OB ιI ιJ ιE : Type}
  {LI I : ιI → Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

/-- Per-port prices compose through an actual activation, preserving the
outer caller's pathwise bound from every private state. -/
theorem comp_handle_cost (A : QMachine OA LJ J LE E) (B : QMachine OB LI I LJ J)
    (c : ιI → ℕ) (d : ιJ → ℕ)
    (hB : ∀ q st, IsCostBounded (portCost c) ((B.handle q).run st) (d q))
    (q : ιE) (s : A.State × B.State) {b : ℕ}
    (hA : IsCostBounded (portCost d) ((A.handle q).run s.1) b) :
    IsCostBounded (portCost c) (((A.comp B).handle q).run s) b := by
  rw [QMachine.comp_handle_run_below]
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  let M := B.below OA (Function.Embedding.refl ((OA ⊕ OB) ⊕ LE q))
  have hb : ∀ j (t : M.State),
      IsCostBounded (portCost (LE := LI) (WZ := (OA ⊕ OB) ⊕ LE q) c)
        ((M.handle j).run t) (portCost (LE := LJ) (WZ := OA ⊕ LE q) d (.inr j)) := by
    rintro (op | ⟨j,f⟩) t
    · change IsCostBounded _ (((B.below OA _).handle (.inl op)).run t) _
      rw [QMachine.below_handle_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
    · change IsCostBounded _ (((B.below OA _).handle (.inr ⟨j,f⟩)).run t) _
      rw [QMachine.below_handle_inr]
      exact portCost_simulate_wireMap _ (hB j t)
  have hr := Machine.isCostBoundedPot_runFrom M (fun _ => rfl) (fun _ => 0)
    (fun j t => by
      simpa only [Nat.add_zero, Nat.zero_add] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (hb j t) (fun _ => le_rfl))) hA s.2
  simpa only [Nat.add_zero, Nat.zero_add] using hr.toIsCostBounded

end Weighted

section Scoped

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {LI : ℕ → IQ → Type}

variable (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun k => Sum.elim (LP k) (LN k)))

/-- Direct setup requests bypass the local simulator and keep their
individual price. Network requests pay for the controller activation. -/
def price {J X : Type} (net : J → ℕ) (setup : X → ℕ) : J ⊕ X → ℕ :=
  Sum.elim net setup

theorem compSim_handle_cost (k : ℕ) (C : Finset (Fin n))
    (localPrice : RoutedNetQ n In IQ → ℕ) (globalPrice : (access D owner C × Q) → ℕ)
    (middle : RoutedNetQ n In NQ → ℕ)
    (hS : ∀ q st, IsCostBounded (portCost (price localPrice globalPrice))
      (((S.machine k C).handle q).run st) (middle q))
    (q : AQ) (st : (A.machine k C).State × (S.machine k C).State) {b : ℕ}
    (hA : IsCostBounded (portCost (price middle globalPrice)) (((A.machine k C).handle q).run st.1) b) :
    IsCostBounded (portCost (price localPrice globalPrice))
      ((((AuthenticatedAbsorb.compSim A S).machine k C).handle q).run st) b := by
  apply comp_handle_cost (A.machine k C) (AuthenticatedAbsorb.passSetup (S.machine k C))
    (price localPrice globalPrice) (price middle globalPrice) _ q st hA
  intro j t
  cases j with
  | inl j => exact hS j t
  | inr g =>
    unfold AuthenticatedAbsorb.passSetup
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

end Scoped

end QromOT.BatchOT.Global.CertifiedSimComposition
