module

public import QromOT.Security.OracleSimulation.PassivePorts
public import QromOT.Security.OracleSimulation.PassiveReads
public import QromOT.Security.OracleSimulation.Parallel
public import QromOT.Security.OracleSimulation.Split

/-! # The protocol oracle implemented by a pair of typed table machines -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable (P : Params) [Nonempty P.Table]

/-- The four protocol ports served by the actual independent typed table machines. -/
noncomputable abbrev protocolTables :=
  (protocolOracleAdapter P).comp (Parallel.pair (tableMain P) (tableBind P))

/-- Every protocol client obtains the audited oracle's output law from the paired typed tables. -/
theorem protocolTables_run : RunEq (protocolTables P) (ro P) := by
  apply runEq_of_place (Equiv.equivOfIsEmpty _ _) Prod.snd
  · simp only [ro, RO.init, protocolTables, QMachine.comp, protocolOracleAdapter, Parallel.pair,
      tableMain, tableBind, TableRO, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    exact PMF.bind_comm _ _ _
  · intro q s
    obtain ⟨_, T, Hb⟩ := s
    cases q with
    | mainRead _ => rfl
    | bindRead _ => rfl
    | mainQuery =>
      change (ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (bits P.Addr + P.w)))
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (typedTableAnswer (mainEnc P)
          (routedAddr (decode P.Addr) (fun _ => false)) T))⟩) >>= fun _ => pure ((), (T, Hb))) = _
      rw [main_gate_eq P]
      rfl
    | bindQuery =>
      change (ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (bits P.Packet + P.wb)))
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (typedTableAnswer (bindEnc P)
          (routedAddr (decode P.Packet) (fun _ => false)) Hb))⟩) >>= fun _ => pure ((), (T, Hb))) = _
      rw [bind_gate_eq P]
      rfl

/-- The four protocol ports implemented by the two independent compressed registers. -/
noncomputable abbrev protocolCompressed :=
  (protocolOracleAdapter P).comp (Parallel.pair (compressedMain P) (compressedBind P))

/-- The compressed pair and the original protocol oracle agree for every client, including
clients that interleave classical reads and coherent queries on the same addresses. -/
theorem protocolCompressed_run : RunEq (protocolCompressed P) (ro P) := by
  intro W Ref α _ _ _ Z ρ
  exact (RunEq.comp (Parallel.congr (main_runEq P) (bind_runEq P)) (protocolOracleAdapter P) Z ρ).trans
    (protocolTables_run P Z ρ)

/-- The typed pair, placed below any outer activation, returns its two stored tables' values
at the requested addresses and preserves both tables. -/
theorem protocolTables_answers (O : Type) {L V : Type}
    (e : (O ⊕ (Empty ⊕ Empty ⊕ Empty)) ⊕ L ↪ V) (T : P.Table) (Hb : P.BindTable) :
    AnswersReads ((protocolTables P).below O e) T Hb ((), T, Hb) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The passive initialization reads the two typed backends at exactly the values used by
the audited initial sampler, with the same law for all private draws. -/
theorem simInit_eq_protocolTableReads (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (O : Type) {L V : Type} (e : (O ⊕ (Empty ⊕ Empty ⊕ Empty)) ⊕ L ↪ V) :
    (ProbOracleComp.sample (simInit P encS H) : ProbOracleComp (ClosedPorts V) (SimSt P)) =
      (do
        let t ← ProbOracleComp.sample (RO.init P)
        let st ← ((protocolTables P).below O e).runFrom (passiveInitReads encS H) ((), t)
        return SimSt.start (st.1.withTables t.1 t.2)) :=
  simInit_eq_readFrom ((protocolTables P).below O e) (fun T Hb => ((), T, Hb))
    (protocolTables_answers P O e) encS H

end QromOT.BatchOTq.Compact
