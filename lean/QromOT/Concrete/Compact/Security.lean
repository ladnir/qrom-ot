import QromOT.Concrete.Compact.Game
import QromOT.Concrete.Compact.Realize

/-! # The canonical soft-decoder profile in the cslib quantum UC experiment

One rank-two, 845-sample module-LWE challenge accounts for the computational term.
All four compact-machine corruption cases are included. The honest decryption term
is the exact finite maximum in `Soft169.decFail profile`. This statement does not
replace that maximum by the paper's numerical bound.
-/

namespace QromOT.BatchOT.Soft169

open BatchOTq Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open BatchOTq.Final
open scoped NNReal

noncomputable abbrev encS : ProbComp profile.EncCoins := ProbComp.uniform EncCoins
noncomputable abbrev keyS : ProbComp profile.KeyCoins := ProbComp.uniform KeyCoins
noncomputable abbrev cfg := Soft169.Sender.config BCH.encode BCH.decode
noncomputable abbrev rowHide := Soft169.Receiver.rowHiding BCH.encode BCH.decode

set_option maxRecDepth 2048

noncomputable def ε := εAll
  (BatchOTq.Receiver.Case.receiverBound profile rowHide)
  (BatchOTq.Sender.Case.senderBound profile (169/2^271) Batch169.ps169 (1/2^41))
  (BatchOTq.Passive.εP profile (sound BCH.encode BCH.decode) rowHide)

theorem bothTails (E : Label → Word) (D : (Fin 317 → ℤ) → Label) :
    QromOT.BatchOT.Passive.BothTails (batchWith E D) (Soft169.Receiver.rowHiding E D) := by
  intro A DU k μ μ' d e v0 v1
  rfl

private theorem realizes_inst : QRealizesUpTo (batchOT profile encS keyS)
      ((fbatchOT profile).toQ (LP := fun _ => LP profile) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst profile 1 1)) ε
      (fun _ : Fin 1 => BatchOTq.Sender.KeyGame profile keyS)
      (fun A => idealAdvC A (Compact.Dispatch.simAll profile encS keyS cfg rowHide))
      (fun A _ => Compact.Dispatch.redC keyS A (fun _ => Compact.Dispatch.redSel profile encS keyS rowHide))
      (redPoly (Compact.Dispatch.redConst profile 1 1)) :=
by
  unfold ε
  apply batchOT_realizesUpTo_compact
  · exact ProbComp.eval_uniform _
  · exact ProbComp.eval_uniform _
  · exact fun _ _ _ _ _ _ => rfl
  · exact bothTails BCH.encode BCH.decode
  · exact fun i => List.mem_finRange i
  · exact Soft169.Sender.cfg_solver BCH.encode BCH.decode
  · exact Batch169.zeroBound169
  · exact Batch169.sepBound169
  · exact Batch169.rankBound169
  · exact uniform_isQueryBounded _
  · exact uniform_isQueryBounded _

/-- Batch OT against one module-LWE game with the exact decoding charge. The
multiplicative version below keeps the precise pivot-conditioning loss. -/
theorem realizes_mlwe :
    QRealizesUpTo (batchOT profile encS keyS)
      ((fbatchOT profile).toQ (LP := fun _ => LP profile) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst profile 1 1))
      (fun pA pZ κ => ε pA pZ κ + (1-Game.pivotSucc))
      (fun _ : Fin 1 => Game.MLWEGame)
      (fun A => idealAdvC A (Compact.Dispatch.simAll profile encS keyS cfg rowHide))
      (fun A _ => Game.switchRed (Compact.Dispatch.redC keyS A (fun _ =>
        Compact.Dispatch.redSel profile encS keyS rowHide)))
      (redPoly (Compact.Dispatch.redConst profile 1 1)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS,hS,hSg,hR,hadv⟩ := realizes_inst AdvQ AdvR LAdv A pA hA
  refine ⟨pS,hS,hSg, fun j κ C => Game.switchMachine_isBounded (hR j κ C),
    fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans ?_⟩
  simp only [Fin.sum_univ_one, Game.adv_linkWith_switchRed]
  let D := Z.linkWith (Compact.Dispatch.redC keyS A (fun _ =>
    Compact.Dispatch.redSel profile encS keyS rowHide)) C
  calc ε pA pZ κ + (BatchOTq.Sender.KeyGame profile keyS).adv D κ z ≤
      ε pA pZ κ + (Game.MLWEGame.adv (Game.switchDist D) κ z + (1-Game.pivotSucc)) :=
        add_le_add le_rfl (Game.keyGame_adv_le keyS (ProbComp.eval_uniform _) D κ z)
    _ = _ := by ring

/-- The exact multiplicative price of conditioning the one-secret reduction on
invertible pivots at all 169 keys. -/
theorem advantage_le_div (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
    [∀ κ q, Finite (LAdv κ q)] (A : RealAdv profile AdvQ AdvR LAdv) (pA : Polynomial ℕ)
    (hA : A.PolyBounded pA) (C : Finset (Fin 2))
    (Z : QEnvironment 2 (BatchInput profile) (OTOutput profile.Output) AdvQ AdvR
      (fun _ => LP profile) LAdv) (pZ : Polynomial ℕ) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
    qAdvantage (batchOT profile encS keyS)
        ((fbatchOT profile).toQ (LP := fun _ => LP profile) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll profile encS keyS cfg rowHide)) C Z κ z ≤
      ε pA pZ κ + Game.MLWEGame.adv (Z.linkWith (Game.switchRed (Compact.Dispatch.redC keyS A
        (fun _ => Compact.Dispatch.redSel profile encS keyS rowHide))) C) κ z / Game.pivotSucc := by
  obtain ⟨-, -, -, -, hadv⟩ := realizes_inst AdvQ AdvR LAdv A pA hA
  refine (hadv C Z pZ hZ κ z).trans (le_of_eq ?_)
  rw [Fin.sum_univ_one, Game.adv_linkWith_switchRed, Game.keyGame_adv_eq_div keyS (ProbComp.eval_uniform _)]

end QromOT.BatchOT.Soft169
