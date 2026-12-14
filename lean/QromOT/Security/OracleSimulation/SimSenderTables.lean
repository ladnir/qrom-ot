module

public import QromOT.Security.OracleSimulation.SimSenderCore

/-! # Classical activations of the corrupt-sender simulator at fixed tables -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
  QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep callF)
open ReceiverCore (Ports ideal)

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]

def attachReply {R : Type} (x : (R × Memory P) × P.Table × P.BindTable) :=
  (x.1.1, x.1.2.attach x.2.1 x.2.2)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
private theorem fresh_overwrite (s : Memory P) (T : P.Table) (K : P.Row → ZMod 2 → P.Key) :
    programFirst (s.table T) (firstFlight s.n) (firstPads s.n) K =
      ({s with programmed := some K}.table T) := by
  rw [programFirst_eq_patch]
  funext ⟨i,a⟩
  cases h : s.programmed with
  | none => simp [Memory.table, Memory.write, h]
  | some old =>
    cases i with
    | addrH =>
      rcases a with ⟨i,b,t,v⟩
      simp only [Memory.table, Memory.write, h, Option.bind_some, firstWrite]
      split <;> rfl
    | addrF =>
      rcases a with ⟨i,b,t⟩
      simp only [Memory.table, Memory.write, h, Option.bind_some, firstWrite]
      split <;> rfl
    | _ => simp [Memory.table, Memory.write, h, firstWrite]

variable {O L U : Type} (e : (O ⊕ Empty ⊕ Empty) ⊕ L ↪ U)
noncomputable abbrev below := (ReceiverCore.tables P).below O e

omit [Nonempty P.OutSeed] in
theorem tables_first (s : Memory P) (T : P.Table) (Hb : P.BindTable) :
    attachReply <$> (below (P := P) e).runFrom (first s) (T,Hb) = pure (simFlight1 (s.attach T Hb)) := by
  erw [first, Machine.runFrom_bind, runFrom_oracle, runFrom_readKeys (answers e s T Hb), pure_bind,
    Machine.runFrom_pure, map_pure]
  unfold simFlight1
  dsimp only [Memory.attach, attachReply]
  rw [fresh_overwrite]
  rfl

theorem tables_decide (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4)
    (T : P.Table) (Hb : P.BindTable) :
    attachReply <$> (below (P := P) e).runFrom (decideS cfg s h f) (T,Hb) =
      ProbOracleComp.sample (simDecideS cfg (s.attach T Hb) h f) := by
  unfold decideS simDecideS
  erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind, ProbOracleComp.sample_bind]
  congr 1
  funext b
  erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind, ProbOracleComp.sample_bind]
  congr 1
  funext ab
  erw [Machine.runFrom_bind, runFrom_oracle, runFrom_readBind (answers e s T Hb), pure_bind,
    Machine.runFrom_bind, runFrom_oracle, runFrom_readDecision (answers e s T Hb), pure_bind]
  let k := fun i a => s.k (i,a)
  by_cases hacc : (decide (Hb f.1 = h) && formatsOk f.1 && passes ((s.table T).viewAt f.1.1 s.ρ) k f b) = true
  · simp only [decisionData, simAccept, Bool.not_false, Bool.true_or, Bool.and_true,
      SimState.sc, Memory.attach] at *
    simp only [k] at hacc
    erw [ite_eq_left hacc, ite_eq_left hacc]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind, ProbOracleComp.sample_bind]
    congr 1
  · simp only [decisionData, simAccept, Bool.not_false, Bool.true_or, Bool.and_true,
      SimState.sc, Memory.attach] at *
    simp only [k] at hacc
    erw [ite_eq_right hacc, ite_eq_right hacc]
    rfl

theorem tables_decision (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4)
    (T : P.Table) (Hb : P.BindTable) :
    attachReply <$> (below (P := P) e).runFrom (decision cfg s h f) (T,Hb) =
      simDecision (V := U) cfg (s.attach T Hb) h f := by
  unfold decision simDecision
  erw [Machine.runFrom_bind, ReceiverCore.tables_ideal, bind_map_left, map_bind]
  congr 1
  funext st
  by_cases hr : recvReady st
  · erw [ite_eq_left hr, ite_eq_left hr, Machine.runFrom_bind, map_bind,
      ← tables_decide e cfg s h f T Hb, bind_map_left]
    congr 1
    funext x
    obtain ⟨⟨r,v⟩,t,hb⟩ := x
    cases r with
    | some m => rfl
    | none =>
      erw [Machine.runFrom_bind, ReceiverCore.tables_ideal, bind_map_left, map_bind]
      rfl
  · erw [ite_eq_right hr, ite_eq_right hr]
    rfl

omit [Nonempty P.OutSeed] in
theorem tables_six (s : Memory P) (h : P.Flight2) (f : P.Flight4) (f6 : P.Flight6)
    (T : P.Table) (Hb : P.BindTable) :
    attachReply <$> (below (P := P) e).runFrom (six s h f f6) (T,Hb) =
      simFlight6 (V := U) (s.attach T Hb) h f f6 := by
  have hf₀ : (s.attach T Hb).fin = s.fin := rfl
  unfold six simFlight6
  rw [hf₀]
  cases hf : s.fin with
  | none => rfl
  | some fin =>
    erw [Machine.runFrom_bind, runFrom_oracle, runFrom_readPairs (answers e s T Hb), pure_bind,
      Machine.runFrom_bind, ReceiverCore.tables_ideal, bind_map_left, map_bind]
    congr 1
    funext _
    erw [Machine.runFrom_bind, ReceiverCore.tables_ideal, bind_map_left, map_bind]
    rfl

theorem tables_recv (cfg : SimConfig P) (s : Memory P) (m : Flight P) (T : P.Table) (Hb : P.BindTable) :
    attachReply <$> (below (P := P) e).runFrom (recv cfg s m) (T,Hb) =
      simRecv (V := U) cfg (s.attach T Hb) m := by
  have hs₀ : (s.attach T Hb).phase = s.phase := rfl
  cases hs : s.phase <;> cases m <;> simp only [recv, simRecv, hs₀, hs] <;> try rfl
  · apply tables_decision
  · apply tables_six

end QromOT.BatchOTq.Compact.SimSender
