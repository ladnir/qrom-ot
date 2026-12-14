import QromOT.Security.FiatShamir.Passive.Test
import QromOT.Security.FiatShamir.FSBothCompressed

/-! # A single four-round simulator for all static corruptions -/
noncomputable section
namespace QromOT.BatchOT.FS.Dispatch
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsQueryBounded)
variable {P : Params}

abbrev MainReg (P : Params) := ROWires P.Addr P.w ⊕ ROWires P.Packet P.wb
abbrev FirstReg (P : Params) := ROWires P.Flight1 P.wb
abbrev SeedReg (P : Params) := ROWires (Digests P) (bits P.Seed)
abbrev Reg (P : Params) := KeyMemory.Workspace P

def recvPos (P : Params) : (Empty ⊕ FirstReg P ⊕ SeedReg P) ⊕ (Empty ⊕ MainReg P) ≃ Reg P :=
  ((Equiv.sumCongr (Equiv.emptySum Empty _) (Equiv.emptySum Empty _)).trans (Equiv.sumComm _ _)).trans (Equiv.emptySum Empty _).symm

def passivePos (P : Params) :
    (Empty ⊕ FirstReg P ⊕ Empty ⊕ SeedReg P) ⊕ (Empty ⊕ MainReg P) ≃ Reg P :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum Empty _)))
    (Equiv.refl _)).trans (recvPos P)

def place {O O' : Type} (e : O ≃ O') (S : FS.Simulator P O) : FS.Simulator P O' where
  State := S.State
  init := S.init
  handle q s := ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl (CutLend P q))).toEmbedding)
    ((S.handle q).run s)

theorem place_world {O O' : Type} [Wires O] [Wires O'] (e : O ≃ O') (S : FS.Simulator P O)
    (κ : ℕ) (C : Finset (Fin 2)) : Compact.RunEq (SimWorld.world (place e S) κ C) (SimWorld.world S κ C) := by
  apply Compact.liftRight_comp_run_map (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) e S (place e S)
    ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C) id (PMF.map_id _).symm
  intro q s
  exact id_map _

theorem place_bound {O O' : Type} (e : O ≃ O') (S : FS.Simulator P O) {n : ℕ} (h : S.IsBounded n) :
    (place e S).IsBounded n := by
  refine ⟨h.1,fun q s => ProbOracleComp.isQueryBounded_simulate_withSamples ?_ (h.2 q s)⟩
  rintro (op|⟨i,w⟩) <;> exact OracleComp.IsCostBounded.query _

variable [Nonempty P.Seed] [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty P.RowPub]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (H : Receiver.Rows.RowHiding P)

def machine (κ : ℕ) (C : Finset (Fin 2)) : FS.Simulator P (Reg P) :=
  if C = ∅ then place (passivePos P) (PassiveReads.sim encS keyS cfg H κ C)
  else if C = {0} then SenderReads.withCompressed keyS cfg
  else if C = {1} then place (recvPos P) (ExtraReads.Receiver.sim encS keyS cfg H κ C)
  else Both.withCompressed

def limit (P : Params) (ck ce : ℕ) :=
  let s := Compact.Dispatch.simConst P ck ce
  max (SenderReads.simBudget P ck) (max (104 * (s+1) + s) (max (19 * (s+1) + s) 1))

theorem machine_bound {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce)
    (κ : ℕ) (C : Finset (Fin 2)) : (machine encS keyS cfg H κ C).IsBounded (limit P ck ce) := by
  unfold machine limit
  split_ifs
  · exact (place_bound _ _ (PassiveReads.simBound cfg H he hk κ C)).mono (by dsimp only; omega)
  · exact (SenderReads.compressed_bound hk cfg).mono (by dsimp only; omega)
  · exact (place_bound _ _ (ExtraReads.Receiver.simBound cfg H he hk κ C)).mono (by dsimp only; omega)
  · exact Both.compressed_budget.mono (by dsimp only; omega)

variable {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)

abbrev sim := SimWorld.attach A (machine encS keyS cfg H)

theorem sim_bound {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (sim encS keyS cfg H A).PolyBounded (Final.simBudget pA (limit P ck ce)) := by
  intro κ C
  simp only [Final.simBudget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C]
  exact (hA κ C).comp (machine_bound encS keyS cfg H hk he κ C)

omit [Nonempty P.Seed] [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty P.RowPub] in
theorem sim_overhead (pA : Polynomial ℕ) (ck ce : ℕ) :
    SimPolyBound (Final.simPoly (limit P ck ce)) pA (Final.simBudget pA (limit P ck ce)) := by
  intro κ
  simp only [Final.simBudget,Final.simPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _


variable (Z : Env P Q R L) (κ : ℕ) (z : List Bool)
abbrev gap (C : Finset (Fin 2)) := qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A (sim encS keyS cfg H A) C Z κ z

private theorem gap_at {O : ℕ → Type} [∀ k, Wires (O k)] (D : (k : ℕ) → Finset (Fin 2) → FS.Simulator P (O k))
    (C : Finset (Fin 2)) (h : Compact.RunEq (SimWorld.world (machine encS keyS cfg H κ C) κ C) (SimWorld.world (D κ C) κ C)) :
    gap encS keyS cfg H A Z κ z C =
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A (SimWorld.attach A D) C Z κ z := by
  unfold gap qAdvantage qExec
  rw [SimWorld.attach_congr A (machine encS keyS cfg H) D κ C h (Z κ z) (Z.init κ z)]

theorem gap_passive : gap encS keyS cfg H A Z κ z ∅ =
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A
      (SimWorld.attach A (PassiveReads.sim encS keyS cfg H)) ∅ Z κ z := by
  apply gap_at
  unfold machine
  rw [ite_eq_left rfl]
  exact place_world _ _ _ _

theorem gap_sender : gap encS keyS cfg H A Z κ z {0} =
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A (SenderReads.simAdv A keyS cfg) {0} Z κ z := by
  apply gap_at
  unfold machine
  rw [ite_eq_right (by decide),ite_eq_left rfl]
  intro _ _ _ _ _ _ _ _
  rfl

theorem gap_receiver : gap encS keyS cfg H A Z κ z {1} =
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A
      (SimWorld.attach A (ExtraReads.Receiver.sim encS keyS cfg H)) {1} Z κ z := by
  apply gap_at
  unfold machine
  rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]
  exact place_world _ _ _ _

theorem gap_both : gap encS keyS cfg H A Z κ z Finset.univ = 0 := by
  have h : Compact.RunEq (SimWorld.world (machine encS keyS cfg H κ Finset.univ) κ Finset.univ)
      (SimWorld.world (Both.withCompressed (P := P)) κ Finset.univ) := by
    unfold machine
    rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
    intro _ _ _ _ _ _ _ _
    rfl
  rw [gap_at encS keyS cfg H A Z κ z (fun _ _ => Both.withCompressed) Finset.univ h]
  unfold qAdvantage qExec
  rw [Both.exactCompressed A encS keyS κ (Z κ z) (Z.init κ z)]
  simp [Cslib.Crypto.Game.advantage]

end QromOT.BatchOT.FS.Dispatch
