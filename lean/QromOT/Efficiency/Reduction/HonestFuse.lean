import QromOT.Efficiency.Reduction.HonestDense

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P : Params} [Nonempty P.Seed]

private theorem fixedChallenge_fuse (T : Digests P → P.Seed) :
    Compact.RunEq ((ChallengePatch.controller P).comp (frozen (Oracles.seedTable P) T))
      (frozen (ChallengePatch.fused P) ((), T)) := by
  apply Compact.runEq_of_placed_steps ((ChallengePatch.controller P).comp (frozen (Oracles.seedTable P) T)) (frozen (ChallengePatch.fused P) ((), T)) (Equiv.refl _) id
  · exact PMF.map_id _
  · intro W Ref _ _ _ p e st d
    have he : (Equiv.sumCongr (Equiv.refl _) (Equiv.refl (ChallengePatch.L P p))).toEmbedding.trans e = e := by
      ext x
      cases x <;> rfl
    rw [he]
    change PMF.map id _ = _
    rw [PMF.map_id]
    let w := Function.Embedding.inr.trans e
    change ProbOracleComp.runWith (closedHandler W) (do
      let _ ← Compact.gateCall w (xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr
        (decode (Digests P)) (fun x => (ChallengePatch.write p x).isSome)) st.2))
      let _ ← Compact.gateCall w (xorGate (Compact.writeAnswer (Oracles.seedEnc P) (decode (Digests P))
        (ChallengePatch.write p)))
      pure ((),st)) d =
      ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall w (xorGate (onBits (fun a : Digests P =>
          code P.Seed (ChallengePatch.patched p st.2 a))))
        pure ((),st)) d
    rw [Compact.run_gate_pair, Compact.write_gate, ← routedAddr_false (decode (Digests P)),
      Oracles.challengeGate]
    rfl



/-- Fixing the challenge table preserves the passive adapter's exact placement law.
In particular, a fresh cache still fetches the protocol prefix on its first activation. -/
theorem denseHonestFront_adapter {O ι : Type} [Wires O] {L E : ι → Type}
    (t : FixedTables.Tables P)
    (K : Closed O (Sum.elim L (ReceiverExchange.InnerL P)) (E ⊕ₒ ReceiverExchange.InnerSpec P)) :
    RunEq (((Seeded.withHashes (denseFront t)).liftRight L E).comp K)
      (((frozen PassiveExchange.adapter (.fresh ⟨t.first,t.challenge⟩)).liftRight L E).comp K) := by
  let F := pair (frozen (Oracles.firstTable P) t.first)
    (frozen (ChallengePatch.fused P) ((),t.challenge))
  have hf : RunEq (denseFront t) F :=
    QMachine.Parallel.congr (fun _ _ => rfl) (fixedChallenge_fuse t.challenge)
  let A := frozen PassiveExchange.adapter (.fresh ⟨t.first,t.challenge⟩)
  have hh : RunEq (((Seeded.withHashes F).liftRight L E).comp K) ((A.liftRight L E).comp K) := by
    apply Compact.liftRight_comp_run_map L E
      (Equiv.equivOfIsEmpty Empty PassiveReads.TabReg) A (Seeded.withHashes F) K
      PassiveReads.stateMap
    · simp only [A, F, frozen, Seeded.withHashes, QMachine.comp, QMachine.Parallel.keepRight,
      QMachine.Parallel.pair, PassiveReads.controller, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
      rfl
    · exact PassiveReads.step
  intro W Ref α _ _ _ Y ρ
  exact (front_run_replace hf K Y ρ).trans (hh Y ρ)

end QromOT.BatchOT.Global.CertifiedFixed
