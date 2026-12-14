import QromOT.Concrete.FSMLWE
import QromOT.Security.FiatShamir.FSDispatch

/-! # Four-round realization of batched OT in the local QROM

Both profiles use one simulator for every static corruption set. The hypothesis
on MLWE concerns its primitive decision game alone. Its budget argument counts
CSLib calls. The separate sender and passive reduction theorems identify the
particular distinguishers, retaining their advantage even without a hardness
hypothesis. Gate complexity is a separate requirement for a QPT interpretation.
-/
noncomputable section
namespace QromOT.BatchOT.FS.Final
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Final.Batch169
variable {P : Params}

/-- A concrete advantage envelope in the native single-challenge MLWE game. -/
def GameBound (G : QGame) (δ : Polynomial ℕ → ℕ → NNReal) : Prop :=
  ∀ (D : QEnvironmentOn G.L G.spec) (p : Polynomial ℕ), D.PolyBounded p →
    ∀ κ z, G.adv D κ z ≤ δ p κ

local instance (P : Params) (q : Query P) : Finite (lend P q) := by
  cases q <;> dsimp [lend] <;> infer_instance

private theorem counts {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L)
    {pA pZ : Polynomial ℕ} (ha : A.PolyBounded pA) (hz : Z.PolyBounded pZ) (b : Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (ReceiverExchange.outerPrice b))
      (((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z)))
      ((countPoly pA pZ).eval κ) := by
  apply isCostBounded_portCost_exec ha hz _ κ C z
  rintro (p|p|q)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases q <;> cases b <;> simp [ReceiverExchange.outerPrice]

/-- Maximum of the passive, corrupt-sender and corrupt-receiver bounds. The
both-corrupt execution has advantage zero. The cutoff may depend on the public budget. -/
def error (P : Params) (S : P.Sound) (H : Receiver.Rows.RowHiding P) (pivot : NNReal)
    (δ : Polynomial ℕ → ℕ → NNReal) (cutoff : ℕ → ℝ) (pA pZ : Polynomial ℕ) (κ : ℕ) : NNReal :=
  let q := (countPoly pA pZ).eval κ
  let passive := BatchOTq.Passive.εP P S H q q + ((δ (PassiveReads.testPoly P 1 1 pA pZ) κ / pivot : NNReal) : ℝ)
  let sender := fsLoss q (1/2^41) + ((δ (KeyMemory.testPoly P 1 pA pZ) κ / pivot : NNReal) : ℝ)
  let receiver := BatchOTq.Receiver.Case.clippedReceiverBound H (cutoff q) q q
  max passive.toNNReal (max sender.toNNReal receiver.toNNReal)

/-- The actual game advantages are charged only in the corruption cases that use MLWE. -/
def caseError (P : Params) (S : P.Sound) (H : Receiver.Rows.RowHiding P) (pivot : NNReal)
    (C : Finset (Fin 2)) (q : ℕ) (c : ℝ) (passive sender : NNReal) : ℝ :=
  if C = ∅ then BatchOTq.Passive.εP P S H q q + ((passive / pivot : NNReal) : ℝ)
  else if C = {0} then ((sender / pivot : NNReal) : ℝ) + fsLoss q (1/2^41)
  else if C = {1} then BatchOTq.Receiver.Case.clippedReceiverBound H c q q
  else 0

private theorem lift_bound {x : NNReal} {y : ℝ} (h : (x : ℝ) ≤ y) : x ≤ y.toNNReal := by
  simpa using Real.toNNReal_mono h

private theorem case_le_error (P : Params) (S : P.Sound) (H : Receiver.Rows.RowHiding P) (pivot : NNReal)
    (δ : Polynomial ℕ → ℕ → NNReal) (cutoff : ℕ → ℝ) (pA pZ : Polynomial ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {x passive sender : NNReal}
    (hp : passive ≤ δ (PassiveReads.testPoly P 1 1 pA pZ) κ)
    (hs : sender ≤ δ (KeyMemory.testPoly P 1 pA pZ) κ)
    (h : let q := (countPoly pA pZ).eval κ
         (x : ℝ) ≤ caseError P S H pivot C q (cutoff q) passive sender) :
    x ≤ error P S H pivot δ cutoff pA pZ κ := by
  unfold caseError at h
  dsimp only at h
  rcases BatchOTq.Final.fin2_cases C with rfl|rfl|rfl|rfl
  · rw [ite_eq_left rfl] at h
    apply le_trans _ (le_max_left _ _)
    exact lift_bound (h.trans (add_le_add le_rfl (NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right hp bot_le))))
  · rw [ite_eq_right (by decide),ite_eq_left rfl,add_comm] at h
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    exact lift_bound (h.trans (add_le_add le_rfl (NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right hs bot_le))))
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl] at h
    exact (lift_bound h).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)] at h
    exact (lift_bound h).trans (by simp)

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})


set_option maxRecDepth 8192 in
/-- End-to-end reduction with the actual MLWE distinguishers and no MLWE hardness premise. -/
theorem fourRound_reference_reduction {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (cutoff : ℝ) (hc : 0 < cutoff) :
    let Dp := BatchOTq.Final.switchDist (PassiveReads.test (P := reference) encS169 keyS169 referenceHiding A Z)
    let Ds := BatchOTq.Final.switchDist (KeyMemory.test (P := reference) keyS169 A Z)
    Dp.PolyBounded (PassiveReads.testPoly reference 1 1 pA pZ) ∧
    Ds.PolyBounded (KeyMemory.testPoly reference 1 pA pZ) ∧
    (Dispatch.gap (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z C : ℝ) ≤
      caseError reference referenceSound referenceHiding BatchOTq.Final.pivotSucc C ((countPoly pA pZ).eval κ) cutoff
        (BatchOTq.Final.MLWEGame.adv Dp κ z) (BatchOTq.Final.MLWEGame.adv Ds κ z) := by
  intro Dp Ds
  let q := (countPoly pA pZ).eval κ
  have hm (C : Finset (Fin 2)) := counts (P := reference) A Z hA hZ true κ C z
  have hb (C : Finset (Fin 2)) := counts (P := reference) A Z hA hZ false κ C z
  obtain ⟨hp,ap⟩ := PassiveReads.referencePassive A Z pA pZ hA hZ κ z q q (hm ∅) (hb ∅)
  obtain ⟨hs,as'⟩ := SenderReads.referenceSender A Z pA pZ hA hZ κ z
  refine ⟨hp,hs,?_⟩
  rcases BatchOTq.Final.fin2_cases C with rfl|rfl|rfl|rfl
  · erw [Dispatch.gap_passive (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z]
    unfold caseError
    rw [ite_eq_left rfl]
    exact ap
  · erw [Dispatch.gap_sender (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z]
    unfold caseError
    rw [ite_eq_right (by decide),ite_eq_left rfl]
    exact as'
  · erw [Dispatch.gap_receiver (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z]
    unfold caseError
    rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]
    exact ExtraReads.Receiver.bound (P := reference) encS169 keyS169 refSimConfig referenceHiding encS169_eval A Z κ z q q cutoff hc (hm {1}) (hb {1})
  · erw [Dispatch.gap_both (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z]
    exact le_rfl

set_option maxRecDepth 8192 in
theorem fourRound_reference_realizesWithin (δ : Polynomial ℕ → ℕ → NNReal) (hMLWE : GameBound BatchOTq.Final.MLWEGame δ)
    (cutoff : ℕ → ℝ) (hc : ∀ q, 0 < cutoff q) :
    QRealizesWithin (protocol reference encS169 keyS169)
      ((fbatchOT reference).toQ (LP := fun _ => LP reference) (LB := fun _ _ => Empty))
      (BatchOTq.Final.simPoly (Dispatch.limit reference 1 1))
      (error reference referenceSound referenceHiding BatchOTq.Final.pivotSucc δ cutoff) := by
  intro Q R L _ A pA hA
  refine ⟨Dispatch.sim (P := reference) encS169 keyS169 refSimConfig referenceHiding A,
    BatchOTq.Final.simBudget pA (Dispatch.limit reference 1 1),
    Dispatch.sim_bound (P := reference) encS169 keyS169 refSimConfig referenceHiding A keyS169_isQueryBounded encS169_isQueryBounded hA,
    Dispatch.sim_overhead (P := reference) pA 1 1,?_⟩
  intro C Z pZ hZ κ z
  let q := (countPoly pA pZ).eval κ
  obtain ⟨hp,hs,hgap⟩ := fourRound_reference_reduction A Z pA pZ hA hZ C κ z (cutoff q) (hc q)
  exact case_le_error reference referenceSound referenceHiding BatchOTq.Final.pivotSucc δ cutoff pA pZ κ C
    (hMLWE _ _ hp κ z) (hMLWE _ _ hs κ z) hgap
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})


set_option maxRecDepth 8192 in
/-- End-to-end reduction with the actual MLWE distinguishers and no MLWE hardness premise. -/
theorem fourRound_compact_reduction {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (cutoff : ℝ) (hc : 0 < cutoff) :
    let Dp := Soft169.Game.switchDist (PassiveReads.test (P := compact) Soft169.encS Soft169.keyS compactHiding A Z)
    let Ds := Soft169.Game.switchDist (KeyMemory.test (P := compact) Soft169.keyS A Z)
    Dp.PolyBounded (PassiveReads.testPoly compact 1 1 pA pZ) ∧
    Ds.PolyBounded (KeyMemory.testPoly compact 1 pA pZ) ∧
    (Dispatch.gap (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z C : ℝ) ≤
      caseError compact compactSound compactHiding Soft169.Game.pivotSucc C ((countPoly pA pZ).eval κ) cutoff
        (Soft169.Game.MLWEGame.adv Dp κ z) (Soft169.Game.MLWEGame.adv Ds κ z) := by
  intro Dp Ds
  let q := (countPoly pA pZ).eval κ
  have hm (C : Finset (Fin 2)) := counts (P := compact) A Z hA hZ true κ C z
  have hb (C : Finset (Fin 2)) := counts (P := compact) A Z hA hZ false κ C z
  obtain ⟨hp,ap⟩ := PassiveReads.compactPassive A Z pA pZ hA hZ κ z q q (hm ∅) (hb ∅)
  obtain ⟨hs,as'⟩ := SenderReads.compactSender A Z pA pZ hA hZ κ z
  refine ⟨hp,hs,?_⟩
  rcases BatchOTq.Final.fin2_cases C with rfl|rfl|rfl|rfl
  · erw [Dispatch.gap_passive (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z]
    unfold caseError
    rw [ite_eq_left rfl]
    exact ap
  · erw [Dispatch.gap_sender (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z]
    unfold caseError
    rw [ite_eq_right (by decide),ite_eq_left rfl]
    exact as'
  · erw [Dispatch.gap_receiver (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z]
    unfold caseError
    rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]
    exact ExtraReads.Receiver.bound (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding (ProbComp.eval_uniform Soft169.EncCoins) A Z κ z q q cutoff hc (hm {1}) (hb {1})
  · erw [Dispatch.gap_both (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z]
    exact le_rfl

set_option maxRecDepth 8192 in
theorem fourRound_compact_realizesWithin (δ : Polynomial ℕ → ℕ → NNReal) (hMLWE : GameBound Soft169.Game.MLWEGame δ)
    (cutoff : ℕ → ℝ) (hc : ∀ q, 0 < cutoff q) :
    QRealizesWithin (protocol compact Soft169.encS Soft169.keyS)
      ((fbatchOT compact).toQ (LP := fun _ => LP compact) (LB := fun _ _ => Empty))
      (BatchOTq.Final.simPoly (Dispatch.limit compact 1 1))
      (error compact compactSound compactHiding Soft169.Game.pivotSucc δ cutoff) := by
  intro Q R L _ A pA hA
  refine ⟨Dispatch.sim (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A,
    BatchOTq.Final.simBudget pA (Dispatch.limit compact 1 1),
    Dispatch.sim_bound (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A (uniform_isQueryBounded Soft169.KeyCoins) (uniform_isQueryBounded Soft169.EncCoins) hA,
    Dispatch.sim_overhead (P := compact) pA 1 1,?_⟩
  intro C Z pZ hZ κ z
  let q := (countPoly pA pZ).eval κ
  obtain ⟨hp,hs,hgap⟩ := fourRound_compact_reduction A Z pA pZ hA hZ C κ z (cutoff q) (hc q)
  exact case_le_error compact compactSound compactHiding Soft169.Game.pivotSucc δ cutoff pA pZ κ C
    (hMLWE _ _ hp κ z) (hMLWE _ _ hs κ z) hgap
end

end QromOT.BatchOT.FS.Final
