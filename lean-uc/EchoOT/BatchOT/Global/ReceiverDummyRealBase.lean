import EchoOT.BatchOT.Global.ReceiverRealShared

/-! # Removing the dummy receiver's empty quantum register -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyReal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-- Appending a relay with zero private wires to the caller preserves every
closed machine run, including measurements entangled with a reference. -/
theorem run_empty {W O ι α Ref : Type} [Wires W] [Wires O] [Fintype Ref] [DecidableEq Ref]
    {L I : ι → Type} (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L I)
    (Y : ProbOracleComp (QPorts W L I) α) (ρ : DeviceState (Wires.card W) Ref Unit) :
    M.run (ProbOracleComp.simulate (wireMap (Function.Embedding.inl : W ↪ W ⊕ Empty)) Y)
        (zeroExtend ρ (Wires.card Empty)) = M.run Y ρ := by
  let f := Equiv.sumAssoc W Empty O
  let g := Equiv.sumCongr (Equiv.refl W) (Equiv.emptySum Empty O).symm
  let e := Function.Embedding.sumMap (Function.Embedding.inl : W ↪ W ⊕ Empty)
    (Function.Embedding.refl O)
  let U := (M.host W).link Y
  have hk : e.trans f.toEmbedding = g.toEmbedding := by
    ext v; cases v <;> rfl
  have h := runWith_closedHandler_wireMap_fst f (ProbOracleComp.simulate (wireMap e) U)
    (zeroExtend (zeroExtend ρ (Wires.card Empty)) (Wires.card O))
  rw [relabelState_sumAssoc_zeroExtend,simulate_wireMap_wireMap,hk] at h
  have k := runWith_closedHandler_wireMap_fst g U (zeroExtend ρ (Wires.card O))
  rw [relabelState_zeroExtend g (fun _ => rfl)] at k
  unfold QMachine.run
  rw [QMachine.host_link_wireMap]
  exact h.symm.trans k

end EchoOT.BatchOT.Global.ReceiverDummyReal
