module

public import QromOT.Security.OracleSimulation.SimSenderTables
public import QromOT.Security.OracleSimulation.PassiveWorld
public import QromOT.Security.OracleSimulation.PatchGate
public import QromOT.Security.OracleSimulation.PlacedSteps

/-! # Replacing the two XOR operations by the audited simulator's single query -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
  QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep callF)
open ReceiverCore (Ports ideal)
open Cslib.Quantum.CompressedOracle

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
private theorem wire_call {V U : Type} (e : V ↪ U) (g : FQ P) :
    ProbOracleComp.simulate (wireMap e) (callF (V := V) g) = callF (V := U) g := by
  unfold callF
  erw [ProbOracleComp.simulate_query, wireMap_inr]
  congr 3
  cases g <;> apply Subsingleton.elim

omit [Nonempty P.Table] in
private theorem wire_recv {V U : Type} (e : V ↪ U) (cfg : SimConfig P) (s : SimState P) (m : Flight P) :
    ProbOracleComp.simulate (wireMap e) (simRecv (V := V) cfg s m) = simRecv (V := U) cfg s m := by
  cases hs : s.phase <;> cases m <;> simp only [simRecv, hs, ProbOracleComp.simulate_pure]
  · unfold simDecision
    erw [ProbOracleComp.simulate_bind, wire_call]
    congr 1
    funext st
    split
    · erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      congr 1
      funext r
      cases r.1 <;> simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind, wire_call]
    · rfl
  · unfold simFlight6
    cases s.fin <;> simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind, wire_call]

def stateMap (s : Memory P × P.Table × P.BindTable) : SimState P := s.1.attach s.2.1 s.2.2

variable [Nonempty P.Seed]

/-- A comparison machine on the table controller's native state and wires. Its main query
uses the single XOR of the patched table. -/
noncomputable def fused (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    Simulator P (Empty ⊕ Empty ⊕ Empty) where
  State := (simSt keyS cfg).State
  init := (simSt keyS cfg).init
  handle
    | .inr (.ro .mainQuery) => fun s => do
      let _ ← ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P))
        (.inl (mainGateOp P (s.1.table s.2.1) Function.Embedding.inr))
      return (.inr none,s)
    | q => (simSt keyS cfg).handle q

theorem tables_init (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    (simS P keyS cfg).init.eval = (simSt keyS cfg).init.eval.map stateMap := by
  simp only [simS, simInit, simSt, withBackends, Parallel.keepRight, Parallel.pair,
    tableMain, tableBind, RoutedOracle.TableRO, QMachine.comp, controller,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

omit [Nonempty P.OutSeed] [Nonempty P.Seed] in
private theorem send_reply {R Q : Type} {O L U : Type} (e : (O ⊕ Empty ⊕ Empty) ⊕ L ↪ U)
    (p : ProbOracleComp (Ports P (O ⊕ L)) (R × Memory P)) (t : P.Table × P.BindTable)
    (r : R → Q) {y : ProbOracleComp (QPorts U (FLend P) (FSpec P)) (R × SimState P)}
    (h : attachReply <$> (below (P := P) e).runFrom p t = y) :
    attachReply <$> (below (P := P) e).runFrom (Prod.map r id <$> p) t = Prod.map r id <$> y := by
  rw [← h]
  erw [Machine.runFrom_map, Functor.map_map, Functor.map_map]
  rfl

abbrev up (L : Type) :=
  (Equiv.sumCongr (Equiv.equivOfIsEmpty Empty (Empty ⊕ Empty ⊕ Empty)) (Equiv.refl L)).toEmbedding

theorem fused_step (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (q : PassiveQ P) (s : (fused keyS cfg).State) :
    Prod.map id stateMap <$> ((fused keyS cfg).handle q).run s =
      ProbOracleComp.simulate (wireMap (up (PassiveL P q))) (((simS P keyS cfg).handle q).run (stateMap s)) := by
  obtain ⟨s,T,Hb⟩ := s
  rcases q with p | q
  · rfl
  cases q with
  | read i => rfl
  | ro c =>
    cases c with
    | mainQuery => rfl
    | bindQuery =>
      change (ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P)) (.inl ⟨_,Function.Embedding.inr,
        .unitary (xorGate (typedTableAnswer (bindEnc P) (RoutedOracle.routedAddr (decode P.Packet)
          (fun _ => false)) Hb))⟩) >>= fun _ =>
        pure ((Sum.inr none : PassiveR P), stateMap (s,T,Hb))) = _
      rw [bind_gate_eq]
      rfl
  | inject i m =>
    change Prod.map id stateMap <$> (((simSt keyS cfg).handle _).run (s,T,Hb)) = _
    erw [QMachine.comp_handle_run_below, Functor.map_map]
    change attachReply <$> (below (P := P) (Function.Embedding.refl _)).runFrom (net cfg (.inject i m) s) (T,Hb) =
      ProbOracleComp.simulate (wireMap _) (simNet cfg (.inject i m) (s.attach T Hb))
    by_cases hi : i = 0
    · simp only [net, simNet, ite_eq_left hi]
      erw [ProbOracleComp.simulate_map, wire_recv]
      apply send_reply
      apply tables_recv
    · simp only [net, simNet, ite_eq_right hi]
      rfl
  | deliver i =>
    change Prod.map id stateMap <$> (((simSt keyS cfg).handle _).run (s,T,Hb)) = _
    erw [QMachine.comp_handle_run_below, Functor.map_map]
    change attachReply <$> (below (P := P) (Function.Embedding.refl _)).runFrom (net cfg (.deliver i) s) (T,Hb) =
      ProbOracleComp.simulate (wireMap _) (simNet cfg (.deliver i) (s.attach T Hb))
    by_cases hi : i = 1
    · simp only [net, simNet, ite_eq_left hi]
      have hp : (s.attach T Hb).phase = s.phase := rfl
      have ho : (s.attach T Hb).sOut = s.sOut := rfl
      rw [hp]
      cases s.phase with
      | start =>
        erw [ProbOracleComp.simulate_pure]
        exact send_reply _ _ _ _ (tables_first _ s T Hb)
      | _ =>
        rw [ho]
        cases s.sOut with
        | none => rfl
        | some m =>
          erw [ProbOracleComp.simulate_map, wire_recv]
          exact send_reply _ _ _ _ (tables_recv _ cfg s m T Hb)
    · simp only [net, simNet, ite_eq_right hi]
      rfl

/-- The normalized simulator reproduces the audited corrupt-sender law from initialization. -/
theorem fused_run (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :
    RunEq (idealWorld (fused keyS cfg) κ {0}) (WidS P keyS cfg κ) :=
  idealWorld_map (Equiv.equivOfIsEmpty _ _) (simS P keyS cfg) (fused keyS cfg) stateMap
    (tables_init keyS cfg) (fused_step keyS cfg) κ {0}

end QromOT.BatchOTq.Compact.SimSender
