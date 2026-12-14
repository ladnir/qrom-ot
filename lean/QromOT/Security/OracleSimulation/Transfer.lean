module

public import QromOT.Security.Receiver.Statement
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Reduction

/-! # Transferring closed-machine equalities to ideal executions and reduction advantages -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

export Cslib.Crypto.Protocols.UC.Quantum.QMachine (RunEq)

namespace RunEq
export Cslib.Crypto.Protocols.UC.Quantum.QMachine.RunEq (comp)
end RunEq

variable {P : Params}

/-- The quantum ideal protocol of the batch ideal functionality. -/
noncomputable abbrev idealProtocol (P : Params) :=
  ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol

/-- The simulator below the real adversary and above the routed ideal functionality. -/
noncomputable abbrev idealWorld {O : Type} (S : Simulator P O) (κ : ℕ) (C : Finset (Fin 2)) :=
  (S.liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
    (((idealProtocol P) κ C).routeCorrupt C)

section Simulator

variable {O O' : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O' κ)]
  {S : (κ : ℕ) → Simulator P (O κ)} {S' : (κ : ℕ) → Simulator P (O' κ)}
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv)
  (κ : ℕ) (C : Finset (Fin 2))

local notation "F" => idealProtocol P

/-- Closing the simulator under an arbitrary real adversary preserves the ideal run equality. -/
theorem idealAdv_run_eq (h : RunEq (idealWorld (S κ) κ C) (idealWorld (S' κ) κ C)) :
    RunEq (qExecMachine F (idealAdv A S) κ C) (qExecMachine F (idealAdv A S') κ C) := by
  intro W Ref α _ _ _ Z ρ
  change (((((A κ C).comp (S κ)).liftRight _ _).comp _).run Z ρ) =
    (((((A κ C).comp (S' κ)).liftRight _ _).comp _).run Z ρ)
  rw [QMachine.liftRight_comp, QMachine.liftRight_comp]
  apply (QMachine.run_comp_assoc _ _ _ Z ρ).trans
  exact (h.comp ((A κ C).liftRight _ _) Z ρ).trans (QMachine.run_comp_assoc _ _ _ Z ρ).symm

/-- Replacing the simulator in the ideal world preserves its distinguishing advantage. -/
theorem idealAdv_advantage_eq {Reg : ℕ → Type} [∀ κ, Wires (Reg κ)]
    (π : QProtocol 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) Reg
      (fun _ => LP P) (fun _ => LN P))
    (h : RunEq (idealWorld (S κ) κ C) (idealWorld (S' κ) κ C))
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv)
    (z : List Bool) :
    qAdvantage π F A (idealAdv A S) C Z κ z = qAdvantage π F A (idealAdv A S') C Z κ z := by
  unfold qAdvantage qExec
  rw [idealAdv_run_eq A κ C h (Z κ z) (Z.init κ z)]

end Simulator

/-- Run equality under each of the two game worlds suffices for a linked reduction replacement. -/
theorem reduction_adv_eq {n : ℕ} {ι : Type} {L : ℕ → ι → Type} {S : ι → Type} (G : QGame)
    (R R' : QReduction n G L S) (κ : ℕ) (C : Finset (Fin n))
    (left : RunEq ((R κ C).comp (G.left κ)) ((R' κ C).comp (G.left κ)))
    (right : RunEq ((R κ C).comp (G.right κ)) ((R' κ C).comp (G.right κ)))
    (Z : QEnvironmentOn L S) (z : List Bool) :
    G.adv (Z.linkWith R C) κ z = G.adv (Z.linkWith R' C) κ z := by
  rw [QGame.adv_linkWith, QGame.adv_linkWith, left (Z κ z) (Z.init κ z),
    right (Z κ z) (Z.init κ z)]

end QromOT.BatchOTq.Compact
