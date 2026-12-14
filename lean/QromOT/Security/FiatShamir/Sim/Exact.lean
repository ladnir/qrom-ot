import QromOT.Security.FiatShamir.Sim.Fusion
import QromOT.Security.FiatShamir.Sim.State

/-! # Exact ideal execution of the compressed four-round sender simulator -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open Receiver.Sim (FLend FSpec)
open ReceiverExchange (OuterRep)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]

set_option maxHeartbeats 1200000 in
theorem fused_step (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (q : _)
    (s : (fused keyS cfg).State) :
    Prod.map id stateMap <$> ((fused keyS cfg).handle q).run s =
      ProbOracleComp.simulate (wireMap (up _)) (((SenderSim.machine keyS cfg).handle q).run (stateMap s)) := by
  obtain ⟨s,⟨T,G⟩,F,h⟩ := s
  let H : Hashes P := ⟨F,h⟩
  rcases q with i | q
  · rfl
  · cases q with
    | read | main => rfl
    | deliver i => exact deliver_step keyS cfg i s T G H
    | inject i m => exact inject_step keyS cfg i m s T G H
    | bind =>
      let e : Fin (bits P.Packet + P.wb) ↪ Reg ⊕ Fin (bits P.Packet + P.wb) := Function.Embedding.inr
      change (do
        let _ ← ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P))
          (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) G))⟩)
        pure ((.inr none : OuterRep P),s.attach T G H)) = _
      rw [Compact.bind_gate_eq]
      rfl
    | first =>
      let e : Fin (bits P.Flight1 + P.wb) ↪ Reg ⊕ Fin (bits P.Flight1 + P.wb) := Function.Embedding.inr
      change (do
        let _ ← ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P))
          (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Oracles.firstEnc P) (routedAddr (decode P.Flight1) (fun _ => false)) H.first))⟩)
        pure ((.inr none : OuterRep P),s.attach T G H)) = _
      rw [Oracles.firstGate]
      rfl
    | challenge =>
      let e : Fin (bits (Digests P) + bits P.Seed) ↪ Reg ⊕ Fin (bits (Digests P) + bits P.Seed) := Function.Embedding.inr
      change (do
        let _ ← ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P))
          (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr (decode (Digests P)) (fun _ => false)) H.challenge))⟩)
        pure ((.inr none : OuterRep P),s.attach T G H)) = _
      rw [Oracles.challengeGate]
      rfl

theorem compressed_world (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (SimWorld.world (withCompressed keyS cfg) κ C)
      (SimWorld.world (SenderSim.machine keyS cfg) κ C) := by
  have last : Compact.RunEq (SimWorld.world (fused keyS cfg) κ C)
      (SimWorld.world (SenderSim.machine keyS cfg) κ C) :=
    Compact.liftRight_comp_run_map (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
      (Equiv.equivOfIsEmpty _ _) (SenderSim.machine keyS cfg) (fused keyS cfg)
      ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C) stateMap (init_map keyS cfg) (fused_step keyS cfg)
  intro W Ref α _ _ _ Z ψ
  exact (switchBackend keyS cfg κ C Z ψ).trans ((fuseWorld keyS cfg κ C Z ψ).trans (last Z ψ))

theorem compressed_execution {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (qExecMachine (Compact.idealProtocol P)
        (SimWorld.attach A (fun _ _ => withCompressed keyS cfg)) κ C)
      (qExecMachine (Compact.idealProtocol P) (SenderSim.adversary A keyS cfg) κ C) :=
  SimWorld.attach_congr A (fun _ _ => withCompressed keyS cfg) (fun _ _ => SenderSim.machine keyS cfg)
    κ C (compressed_world keyS cfg κ C)

end QromOT.BatchOT.FS.SenderReads
