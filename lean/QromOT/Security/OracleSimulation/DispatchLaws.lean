module

public import QromOT.Security.OracleSimulation.Dispatch

/-! # Exact ideal-execution and key-game transport for the shared-register dispatch -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.Dispatch

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq QromOT.BatchOTq.Sender
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-- Link the environment-facing adversary to a reduction on an arbitrary fixed register. -/
noncomputable def redC [Nonempty P.RowPub] (keyS : ProbComp P.KeyCoins) {AdvQ AdvR O : Type} [Wires O]
    {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (sel : ℕ → Finset (Fin 2) → SenderRed P O) :
    QExecReduction 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv (KeyGame P keyS) where
  Reg κ := A.Reg κ ⊕ O
  machine κ C := ((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (sel κ C)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]

theorem world (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : RowHiding P) (κ : ℕ) (C : Finset (Fin 2))
    (hr : RunEq (idealWorld (ReceiverCore.simRc encS) κ {1})
      (idealWorld (Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS) κ) κ {1})) :
    RunEq (idealWorld (simAll P encS keyS cfg H κ C) κ C)
      (idealWorld (Final.simAll P encS keyS cfg H κ C) κ C) := by
  rcases Final.fin2_cases C with rfl | rfl | rfl | rfl
  · rw [Final.simAll_empty]
    simp only [simAll, Final.ite_of_neg (show (∅ : Finset (Fin 2)) ≠ {0} by decide),
      Final.ite_of_neg (show (∅ : Finset (Fin 2)) ≠ {1} by decide)]
    intro W Ref α _ _ _ Z ρ
    exact (placeSim_world _ _ κ ∅ Z ρ).trans (simPc_run encS H κ Z ρ)
  · rw [Final.simAll_zero]
    simp only [simAll]
    exact SimSender.simSc_run keyS cfg κ
  · rw [Final.simAll_one]
    simp only [simAll, Final.ite_of_neg (show ({1} : Finset (Fin 2)) ≠ {0} by decide)]
    exact hr
  · rw [Final.simAll_univ]
    simp only [simAll, Final.ite_of_neg (show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide),
      Final.ite_of_neg (show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide),
      Final.ite_of_neg (show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide)]
    intro W Ref α _ _ _ Z ρ
    exact (placeSim_world _ _ κ Finset.univ Z ρ).trans (simBc_run P κ Z ρ)

theorem red_world (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : RowHiding P) (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (C : Finset (Fin 2))
    (h : RunEq ((ActiveReduction.compact keyS).comp ((keyWorld P law) κ))
      ((Sender.Key.R0 P keyS cfg).comp ((keyWorld P law) κ))) :
    RunEq ((redSel P encS keyS H C).comp ((keyWorld P law) κ))
      ((Final.redSel P encS keyS cfg H C).comp ((keyWorld P law) κ)) := by
  by_cases hc : C = ∅
  · subst C
    rw [Final.redSel_empty]
    rw [redSel, Final.ite_of_pos rfl]
    exact passiveRed_run P encS keyS H law κ
  · rw [Final.redSel_of_ne _ _ _ _ _ hc]
    rw [redSel, Final.ite_of_neg hc]
    exact h

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} [Nonempty P.RowPub]

private theorem linked_run (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : RowHiding P) (A : RealAdv P AdvQ AdvR LAdv) (law : ProbComp (Lattice.Challenge P))
    (κ : ℕ) (C : Finset (Fin 2)) (h : RunEq ((ActiveReduction.compact keyS).comp ((keyWorld P law) κ))
      ((Sender.Key.R0 P keyS cfg).comp ((keyWorld P law) κ))) :
    RunEq (((redC keyS A (fun _ => redSel P encS keyS H)) κ C).comp ((keyWorld P law) κ))
      (((Final.redC keyS A (fun _ => Final.redSel P encS keyS cfg H)) κ C).comp ((keyWorld P law) κ)) := by
  intro W Ref α _ _ _ Z ρ
  let A' := (A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  exact (QMachine.run_comp_assoc A' _ _ Z ρ).trans <|
    (RunEq.comp (red_world encS keyS cfg H law κ C h) A' Z ρ).trans (QMachine.run_comp_assoc _ _ _ Z ρ).symm

theorem red_adv (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : RowHiding P) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ) (C : Finset (Fin 2))
    (h : ∀ law : ProbComp (Lattice.Challenge P), RunEq ((ActiveReduction.compact keyS).comp ((keyWorld P law) κ))
      ((Sender.Key.R0 P keyS cfg).comp ((keyWorld P law) κ)))
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv) (z : List Bool) :
    (KeyGame P keyS).adv (Z.linkWith (redC keyS A (fun _ => redSel P encS keyS H)) C) κ z =
      (KeyGame P keyS).adv (Z.linkWith (Final.redC keyS A (fun _ => Final.redSel P encS keyS cfg H)) C) κ z :=
  reduction_adv_eq _ _ _ κ C (linked_run encS keyS cfg H A _ κ C (h _))
    (linked_run encS keyS cfg H A _ κ C (h _)) Z z

end QromOT.BatchOTq.Compact.Dispatch
