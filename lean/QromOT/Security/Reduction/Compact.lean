import QromOT.Security.OracleSimulation.DispatchLaws
import QromOT.Security.OracleSimulation.ActiveReductionRunSmall
import QromOT.Security.OracleSimulation.ReceiverMatch
import QromOT.Security.Reduction.Main

/-! # Four-case assembly with compact simulators and compact key-game reductions

`QRealizesUpTo` constrains the simulator and the reduction only through `IsBounded`, which counts
calls: one compressed-oracle query on the dense register and one uniform draw from any finite
type each count once, and classical work between calls is free. The constants `simConst` and
`redConst` are therefore call bounds, not runtime bounds.
-/

namespace QromOT.BatchOTq.Final

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open OracleComp (IsQueryBounded)

variable {P : Params} [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Assemble the compact witness using the finite-read receiver and active reduction identities.
The four protocol case bounds come from the audited batch OT theorem. -/
theorem batchOT_realizesUpTo_compact (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (H : RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (hboth : BothTails P H)
    (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)
    {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps) (hr : RankBound P pr)
    {ck ce : ℕ} (hck : IsQueryBounded keyS ck) (hce : IsQueryBounded encS ce) :
    QRealizesUpTo (batchOT P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst P ck ce))
      (εAll (Receiver.Case.receiverBound P H) (Sender.Case.senderBound P pz ps pr)
        (Passive.εP P S H))
      (fun _ : Fin 1 => Sender.KeyGame P keyS)
      (fun A => idealAdvC A (Compact.Dispatch.simAll P encS keyS scfg H))
      (fun A _ => Compact.Dispatch.redC keyS A (fun _ => Compact.Dispatch.redSel P encS keyS H))
      (redPoly (Compact.Dispatch.redConst P ck ce)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  refine ⟨simBudget pA (Compact.Dispatch.simConst P ck ce), fun κ C => ?_, fun κ => ?_, fun _ κ C => ?_,
    fun C Z pZ hZ κ z => ?_⟩
  · refine ((hA κ C).comp (Compact.Dispatch.simAll_budget P scfg H hck hce κ C)).mono (le_of_eq ?_)
    simp only [simBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  · simp only [simBudget, simPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _
  · refine ((QMachine.isBounded_liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
      (hA κ C)).comp (Compact.Dispatch.redSel_budget P H hck hce C)).mono ?_
    simp only [redPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  · obtain ⟨_, _, _, _, hadv⟩ := batchOT_realizesUpTo encS keyS scfg H S hk he hfmt hboth
      hrows hsolve hz hs hr hck hce AdvQ AdvR LAdv A pA hA
    have hold := hadv C Z pZ hZ κ z
    simp only [Fin.sum_univ_one] at hold ⊢
    have hideal := Compact.idealAdv_advantage_eq (S := fun k => Compact.Dispatch.simAll P encS keyS scfg H k C)
      (S' := fun k => simAll P encS keyS scfg H k C) A κ C (batchOT P encS keyS)
      (Compact.Dispatch.world encS keyS scfg H κ C (Compact.ReceiverCore.simRc_run encS κ {1})) Z z
    have hred := Compact.Dispatch.red_adv encS keyS scfg H A κ C (fun law => Compact.ActiveReduction.compact_audited scfg law κ keyS) Z z
    rw [hred]
    exact hideal.le.trans hold

end QromOT.BatchOTq.Final
