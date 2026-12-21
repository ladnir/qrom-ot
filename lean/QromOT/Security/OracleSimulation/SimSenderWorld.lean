module

public import QromOT.Security.OracleSimulation.SimSenderFusion

/-! # Exact law of the compressed corrupt-sender simulator in its ideal world -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
  QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep callF)
open ReceiverCore (Ports ideal)

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]

open Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable [Nonempty P.Seed]

set_option maxHeartbeats 600000 in
/-- The two operations of a main query act on the same borrowed wires and give one XOR by
the current simulated table, including on states entangled with an external reference. -/
theorem simSt_fused_run (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simSt keyS cfg) κ C) (idealWorld (fused keyS cfg) κ C) := by
  apply runEq_of_placed_steps (idealWorld (simSt keyS cfg) κ C) (idealWorld (fused keyS cfg) κ C) (Equiv.refl _) id
  · exact PMF.map_id _
  · intro W Ref _ _ _ q e s d
    have he : (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).toEmbedding.trans e = e := by
      ext x
      cases x <;> rfl
    rw [he]
    change PMF.map id _ = _
    rw [PMF.map_id]
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rfl
    · rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rfl
      | ro c =>
        cases c with
        | bindQuery => rfl
        | mainQuery =>
          obtain ⟨⟨m,T,Hb⟩,sF⟩ := s
          let wires := Function.Embedding.inr.trans e
          change ProbOracleComp.runWith (closedHandler W) (do
            let _ ← gateCall wires (xorGate (typedTableAnswer (mainEnc P)
              (routedAddr (decode P.Addr) (fun a => (m.write a).isSome)) T))
            let _ ← gateCall wires (xorGate (writeAnswer (mainEnc P) (decode P.Addr) m.write))
            pure ((Sum.inr none : PassiveR P), (m,T,Hb), sF)) d =
            ProbOracleComp.runWith (closedHandler W) (do
              let _ ← gateCall wires (xorGate (mainFun P (m.table T)))
              pure ((Sum.inr none : PassiveR P), (m,T,Hb), sF)) d
          erw [run_gate_pair, write_gate, ← routedAddr_false (decode P.Addr), main_gate_eq]
          rfl

/-- The native compressed simulator gives the exact audited corrupt-sender ideal execution
for every program and starting joint state. -/
theorem simSc_run (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :
    RunEq (idealWorld (simSc keyS cfg) κ {0}) (WidS P keyS cfg κ) := by
  intro W Ref α _ _ _ Z ρ
  exact (simSc_table_run keyS cfg κ {0} Z ρ).trans <|
    (simSt_fused_run keyS cfg κ {0} Z ρ).trans (fused_run keyS cfg κ Z ρ)

end QromOT.BatchOTq.Compact.SimSender
