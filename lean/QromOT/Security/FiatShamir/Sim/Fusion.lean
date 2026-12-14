import QromOT.Security.FiatShamir.Sim.Run

/-! # Coherent queries to the programmed sender oracle -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open CorruptSender
open Receiver.Sim (FLend FSpec)
open ReceiverExchange (OuterRep)
variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty P.RowPub] [Nonempty P.Seed]

/-- The table backend with the masked query and programmed answer combined into one gate. -/
def fused (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) : FS.Simulator P Reg where
  State := (withTables keyS cfg).State
  init := (withTables keyS cfg).init
  handle
    | .inr .main => fun s => do
      let _ ← ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P))
        (.inl (⟨_,Function.Embedding.inr,.unitary (xorGate (mainFun P (effective s.1.setup.write s.2.1.1)))⟩))
      return (.inr none,s)
    | q => (withTables keyS cfg).handle q

omit [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty P.RowPub] [Nonempty P.Seed] in
private theorem run_programmed {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (e : Fin (bits P.Addr + P.w) ↪ W) (w : KeyMemory.Write P) (T : P.Table) (x : α)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← Compact.gateCall e (xorGate (typedTableAnswer (Compact.mainEnc P)
        (routedAddr (decode P.Addr) (fun a => (w a).isSome)) T))
      let _ ← Compact.gateCall e (xorGate (Compact.writeAnswer (Compact.mainEnc P) (decode P.Addr) w))
      pure x) d = ProbOracleComp.runWith (closedHandler W) (do
      let _ ← Compact.gateCall e (xorGate (mainFun P (effective w T)))
      pure x) d := by
  rw [Compact.run_gate_pair, Compact.write_gate, ← routedAddr_false (decode P.Addr), Compact.main_gate_eq]
  rfl

set_option maxHeartbeats 2400000 in
theorem fuseWorld (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (SimWorld.world (withTables keyS cfg) κ C) (SimWorld.world (fused keyS cfg) κ C) := by
  apply Compact.runEq_of_placed_steps (SimWorld.world (withTables keyS cfg) κ C) (SimWorld.world (fused keyS cfg) κ C) (Equiv.refl _) id
  · exact PMF.map_id _
  · intro W Ref _ _ _ q e s d
    have he : (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).toEmbedding.trans e = e := by
      ext x
      cases x <;> rfl
    rw [he]
    change PMF.map id _ = _
    rw [PMF.map_id]
    rcases q with ⟨i,x⟩ | ⟨i,x⟩ | q
    · rfl
    · rfl
    · cases q with
      | deliver | read | inject | bind | first | challenge => rfl
      | main =>
        obtain ⟨⟨s,⟨T,G⟩,F,H⟩,bs⟩ := s
        let wires := Function.Embedding.inr.trans e
        change ProbOracleComp.runWith (closedHandler W) (do
          let _ ← Compact.gateCall wires (xorGate (typedTableAnswer (Compact.mainEnc P)
            (routedAddr (decode P.Addr) (fun a => (s.setup.write a).isSome)) T))
          let _ ← Compact.gateCall wires (xorGate (Compact.writeAnswer (Compact.mainEnc P) (decode P.Addr) s.setup.write))
          pure ((Sum.inr none : OuterRep P), (s,(T,G),F,H),bs)) d =
          ProbOracleComp.runWith (closedHandler W) (do
            let _ ← Compact.gateCall wires (xorGate (mainFun P (effective s.setup.write T)))
            pure ((Sum.inr none : OuterRep P), (s,(T,G),F,H),bs)) d
        exact run_programmed wires s.setup.write T ((Sum.inr none : OuterRep P), (s,(T,G),F,H),bs) d

end QromOT.BatchOT.FS.SenderReads
