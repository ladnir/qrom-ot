module

public import QromOT.Security.OracleSimulation.DispatchRegisters
public import QromOT.Security.OracleSimulation.SimSenderWorld
public import QromOT.Security.OracleSimulation.SimSenderBudget
public import QromOT.Security.OracleSimulation.ReceiverWorld
public import QromOT.Security.OracleSimulation.Pilot
public import QromOT.Security.OracleSimulation.PassiveReductionRun
public import QromOT.Security.OracleSimulation.PassiveReductionBudget
public import QromOT.Security.OracleSimulation.ActiveReductionBudget
public import QromOT.Security.Reduction.Realize

/-! # Compact simulator and key-game reduction selected by the corrupted set -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.Dispatch

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq QromOT.BatchOTq.Sender
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open RoutedOracle (ROWires)
open OracleComp (IsQueryBounded)

variable {P : Params}

abbrev SimReg (P : Params) := Empty ⊕ ROWires P.Addr P.w ⊕ ROWires P.Packet P.wb
abbrev RedReg (P : Params) := Empty ⊕ ROWires P.Addr P.w ⊕ ROWires P.Addr P.w ⊕ ROWires P.Packet P.wb

/-- Place the simulator on an equivalent register, preserving the lending of each port. -/
def placeSim {O O' : Type} (e : O ≃ O') (S : Simulator P O) : Simulator P O' where
  State := S.State
  init := S.init
  handle q s := ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl (PassiveL P q))).toEmbedding)
    ((S.handle q).run s)

theorem placeSim_world {O O' : Type} [Wires O] [Wires O'] (e : O ≃ O') (S : Simulator P O)
    (κ : ℕ) (C : Finset (Fin 2)) : RunEq (idealWorld (placeSim e S) κ C) (idealWorld S κ C) := by
  apply idealWorld_map e S (placeSim e S) id (PMF.map_id _).symm
  intro q s
  change id <$> _ = _
  exact id_map _

theorem placeSim_budget {O O' : Type} (e : O ≃ O') {S : Simulator P O} {t : ℕ} (h : S.IsBounded t) :
    (placeSim e S).IsBounded t := by
  refine ⟨h.1, fun q s => ProbOracleComp.isQueryBounded_simulate_withSamples ?_ (h.2 q s)⟩
  rintro (op | ⟨g,w⟩) <;> exact OracleComp.IsCostBounded.query _

variable (P) [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]

noncomputable def simAll (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (H : RowHiding P) (_κ : ℕ) (C : Finset (Fin 2)) : Simulator P (SimReg P) :=
  if C = {0} then SimSender.simSc keyS scfg
  else if C = {1} then ReceiverCore.simRc encS
  else if C = ∅ then placeSim (Equiv.sumCongr (Equiv.refl Empty) (Equiv.emptySum Empty _)) (simPc encS H)
  else placeSim (Equiv.emptySum Empty _).symm (simBc P)

def simConst (ck ce : ℕ) : ℕ := max
  ((Fintype.card (P.Row × ZMod 2) * ck + SimSender.handlerBudget P) * 4 + 3)
  (max ((max (Fintype.card P.Row * ce + 7)
    (max (5 * Fintype.card P.Row + Fintype.card P.Check + 4) (4 + P.n))) * 4 + 3)
    (max ((Fintype.card P.Row * ce + 5 * Fintype.card P.Row + Fintype.card P.Check + 11) * 8 + 7) 1))

theorem simAll_budget {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    (scfg : SimConfig P) (H : RowHiding P) {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce)
    (κ : ℕ) (C : Finset (Fin 2)) : (simAll P encS keyS scfg H κ C).IsBounded (simConst P ck ce) := by
  unfold simAll simConst
  split_ifs
  · exact (SimSender.simSc_isBounded scfg hk).mono (by omega)
  · exact (ReceiverCore.simRc_isBounded he).mono (by omega)
  · exact (placeSim_budget _ (simPc_isBounded H he)).mono (by omega)
  · exact (placeSim_budget _ (simBc_isBounded P)).mono (by omega)

noncomputable abbrev passiveRed (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) : SenderRed P (RedReg P) :=
  PassiveReduction.withOracle (passiveOracle P) encS keyS H

noncomputable def redSel (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (C : Finset (Fin 2)) : SenderRed P (RedReg P) :=
  if C = ∅ then passiveRed P encS keyS H else ActiveReduction.compact keyS

def redConst (ck ce : ℕ) := max (PassiveReduction.budget P ck ce * 4 + 3) (ActiveReduction.budget P ck * 4 + 3)

theorem passiveRed_budget {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    (H : RowHiding P) {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    (passiveRed P encS keyS H).IsBounded (PassiveReduction.budget P ck ce * 4 + 3) :=
  (PassiveReduction.controller_bound H hk he).comp
    (keepRight_bound _ (fun _ : KeyQ => Empty) (KeySpec P) (passiveOracle_budget P))

theorem redSel_budget {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    (H : RowHiding P) {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce)
    (C : Finset (Fin 2)) : (redSel P encS keyS H C).IsBounded (redConst P ck ce) := by
  unfold redSel redConst
  split
  · exact (passiveRed_budget P H hk he).mono (Nat.le_max_left _ _)
  · exact (ActiveReduction.compact_bound hk).mono (Nat.le_max_right _ _)

theorem passiveRed_run (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) :
    RunEq ((passiveRed P encS keyS H).comp ((keyWorld P law) κ))
      ((Passive.Key.R0P P encS keyS H).comp ((keyWorld P law) κ)) := by
  intro W Ref α _ _ _ Z ρ
  exact (Interchange.reduction_world_congr (PassiveReduction.controller encS keyS H)
    ((keyWorld P law) κ) (passiveOracle_run P) Z ρ).trans
      (PassiveReduction.compact_audited encS keyS H law κ Z ρ)

end QromOT.BatchOTq.Compact.Dispatch
