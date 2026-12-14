import QromOT.Security.Reduction.Compact
import QromOT.Security.Reduction.MLWE

/-! # The 128-output batch OT with compact simulators and a single-challenge MLWE reduction

The four simulators and both lattice reductions use routed compressed-oracle machines.
The bounds count native operations. The distinguishing terms are those of the original
batch169 proof.

The bounds count calls, not time: one compressed-oracle query on the dense register and one
uniform draw from any finite type each count once, and classical work between calls is free.
They are therefore not a runtime bound; the compact constants exceed the table headline's only
because more work is counted. Per-corruption-set bounds for these machines, at the true query
counts, are in `Final/Batch169/CompactConcrete.lean`.
-/

namespace QromOT.BatchOTq.Final

open QromOT.BatchOT QromOT.BatchOT.Instance QromOT.BatchOTq
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Final.Batch169
open scoped NNReal

/-- Concrete four-case realization with 169 raw rows and 128 output OTs. -/
theorem batchOT_realizes_batch169_compact :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst batch169 1 1))
      (εAll (Receiver.Case.receiverBound batch169 Receiver.Hiding169.rowHiding169)
        (Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41))
        (Passive.εP batch169 sound169 Receiver.Hiding169.rowHiding169))
      (fun _ : Fin 1 => Sender.KeyGame batch169 keyS169)
      (fun A => idealAdvC A
        (Compact.Dispatch.simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => Compact.Dispatch.redC keyS169 A (fun _ =>
        Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169))
      (redPoly (Compact.Dispatch.redConst batch169 1 1)) :=
  batchOT_realizesUpTo_compact encS169 keyS169 CorruptSender.Batch169.cfg169
    Receiver.Hiding169.rowHiding169 sound169 keyS169_eval encS169_eval honestFormat169
    bothTails169 hrows169 hsolve169 zeroBound169 sepBound169 rankBound169
    keyS169_isQueryBounded encS169_isQueryBounded

/-- The same theorem with the explicit sum of the three nonzero error bounds. -/
theorem batchOT_realizes_batch169_compact_le :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst batch169 1 1)) ε169
      (fun _ : Fin 1 => Sender.KeyGame batch169 keyS169)
      (fun A => idealAdvC A
        (Compact.Dispatch.simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => Compact.Dispatch.redC keyS169 A (fun _ =>
        Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169))
      (redPoly (Compact.Dispatch.redConst batch169 1 1)) :=
  QEmulatesUpTo.mono batchOT_realizes_batch169_compact εAll_batch169_le

/-- Reduction to one rank-two module-LWE challenge with 845 samples. -/
theorem batchOT_realizes_batch169_compact_mlwe :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst batch169 1 1)) (fun pA pZ κ => ε169 pA pZ κ + (1 - pivotSucc))
      (fun _ : Fin 1 => MLWEGame)
      (fun A => idealAdvC A
        (Compact.Dispatch.simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
        Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169)))
      (redPoly (Compact.Dispatch.redConst batch169 1 1)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS, hS, hSg, hR, hadv⟩ := batchOT_realizes_batch169_compact_le AdvQ AdvR LAdv A pA hA
  refine ⟨pS, hS, hSg, fun j κ C => switchMachine_isBounded (hR j κ C),
    fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans ?_⟩
  simp only [Fin.sum_univ_one, adv_linkWith_switchRed]
  calc ε169 pA pZ κ + (Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (Compact.Dispatch.redC keyS169 A fun _ => Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169) C) κ z ≤
        ε169 pA pZ κ + (MLWEGame.adv (switchDist (Z.linkWith (Compact.Dispatch.redC keyS169 A fun _ =>
            Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169) C)) κ z + (1 - pivotSucc)) :=
        add_le_add le_rfl (keyGame_adv_le keyS169 keyS169_eval _ κ z)
    _ = _ := by ring

/-- Multiplicative form of the pivot cost for each interactive test. -/
theorem batchOT_batch169_compact_mlwe_le_div (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
    [∀ κ q, Finite (LAdv κ q)] (A : RealAdv batch169 AdvQ AdvR LAdv) (pA : Polynomial ℕ)
    (hA : A.PolyBounded pA) (C : Finset (Fin 2))
    (Z : QEnvironment 2 (BatchInput batch169) (OTOutput batch169.Output) AdvQ AdvR
      (fun _ => LP batch169) LAdv) (pZ : Polynomial ℕ) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
    qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169)) C Z κ z ≤
      ε169 pA pZ κ + MLWEGame.adv (Z.linkWith (switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
        Compact.Dispatch.redSel batch169 encS169 keyS169 Receiver.Hiding169.rowHiding169))) C) κ z / pivotSucc := by
  obtain ⟨-, -, -, -, hadv⟩ := batchOT_realizes_batch169_compact_le AdvQ AdvR LAdv A pA hA
  refine (hadv C Z pZ hZ κ z).trans (le_of_eq ?_)
  rw [Fin.sum_univ_one, adv_linkWith_switchRed, keyGame_adv_eq_div keyS169 keyS169_eval]

end QromOT.BatchOTq.Final
