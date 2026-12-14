import QromOT.Security.FiatShamir.Sim.Run

/-! # Initial state and network calls of the bounded sender simulator -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Receiver.Sim (FLend FSpec FQ callF)
open ReceiverExchange (OuterRep)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]

def stateMap (st : Memory P × Shared P) := st.1.attach st.2.1.1 st.2.1.2 ⟨st.2.2.1,st.2.2.2⟩

private theorem swapInit {α β γ δ : Type} (p : PMF α) (q : PMF β) (mk : α → γ) (f : γ × β → δ) :
    (p.bind fun x => q.map (fun y => f (mk x,y))) = (q.bind fun y => (p.map mk).map (fun z => (z,y))).map f := by
  rw [PMF.map_bind]
  simp only [← PMF.bind_pure_comp,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
  rw [PMF.bind_comm]
  rfl

theorem init_map (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    (SenderSim.init keyS).eval = (withTables keyS cfg).init.eval.map stateMap := by
  rw [← setupLaw keyS,QMachine.comp_init_eval]
  change _ = ((Oracles.tables P).init.eval.bind fun st =>
    ((controller keyS cfg).init.eval.map (fun s => (s,st)))).map stateMap
  change _ = ((Oracles.tables P).init.eval.bind fun st =>
    (((fun d => ({setup := d} : Memory P)) <$> Setup.sample keyS).eval.map (fun s => (s,st)))).map stateMap
  erw [ProbComp.eval_map]
  exact swapInit (Setup.sample keyS).eval (Oracles.tables P).init.eval (fun d => ({setup := d} : Memory P)) stateMap

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.RowPub] [Nonempty P.OutSeed] in
private theorem mapF {V W : Type} (e : V ↪ W) (g : FQ P) :
    ProbOracleComp.simulate (wireMap e) (callF (V := V) g) = callF (V := W) g := by
  unfold callF
  erw [ProbOracleComp.simulate_query,wireMap_inr]
  congr 3
  cases g <;> apply Subsingleton.elim

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.RowPub] in
theorem map_recv {V W : Type} (e : V ↪ W) (cfg : SimConfig P) (s : SenderSim.Private P) (m : Message P) :
    ProbOracleComp.simulate (wireMap e) (SenderSim.recv (V := V) cfg s m) = SenderSim.recv (V := W) cfg s m := by
  cases hs : s.phase <;> cases m <;> simp only [SenderSim.recv,hs,ProbOracleComp.simulate_pure]
  · erw [ProbOracleComp.simulate_bind,mapF]
    apply congrArg _
    funext st
    split
    · erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample]
      apply congrArg _
      funext a
      split
      · erw [ProbOracleComp.simulate_bind,mapF]
        rfl
      · rfl
    · rfl
  · erw [ProbOracleComp.simulate_bind,mapF]
    apply congrArg _
    funext a
    erw [ProbOracleComp.simulate_bind,mapF]
    rfl

def pack {α : Type} (r : (α × Memory P) × Shared P) := (r.1.1,stateMap (r.1.2,r.2))

omit [Nonempty P.RowPub] [Nonempty P.OutSeed] in
theorem run_first {L W : Type} (e : Reg ⊕ L ↪ W) (s : Memory P) (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    pack <$> ((tab (P := P)).below Empty e).runFrom (first s) ((T,G),H.first,H.challenge) =
      pure (Prod.map .inr id (SenderSim.keyReply (s.attach T G H))) := by
  let st : Shared P := ((T,G),H.first,H.challenge)
  have step : ((Oracles.tables P).below Empty e).runFrom (KeyMemory.firstRead (firstFlight s.setup.n)) st =
      pure (H.first (firstFlight s.setup.n),st) := rfl
  erw [first,Machine.runFrom_bind,run_lift,step,ProbOracleComp.simulate_pure,pure_bind]
  rfl

omit [Nonempty P.RowPub] in
theorem run_reply {L W : Type} (e : Reg ⊕ L ↪ W) (cfg : SimConfig P) (s : Memory P)
    (m : Message P) (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    pack <$> ((tab (P := P)).below Empty e).runFrom (Prod.map (.inr : _ → OuterRep P) id <$> recv cfg s m)
      ((T,G),H.first,H.challenge) = Prod.map .inr id <$> SenderSim.recv (V := W) cfg (s.attach T G H) m := by
  rw [← run_recv e cfg s m T G H]
  erw [Machine.runFrom_map,Functor.map_map,Functor.map_map]
  rfl


abbrev up (L : Type) :=
  (Equiv.sumCongr (Equiv.equivOfIsEmpty Empty Reg) (Equiv.refl L)).toEmbedding

theorem deliver_step (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (i : Fin 2) (s : Memory P)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    Prod.map id stateMap <$> (((withTables keyS cfg).handle (.inr (.deliver i))).run (s,(T,G),H.first,H.challenge)) =
      ProbOracleComp.simulate (wireMap (up _)) (SenderSim.net cfg (.deliver i) (s.attach T G H)) := by
  erw [QMachine.comp_handle_run_below,Functor.map_map]
  change pack <$> ((tab (P := P)).below Empty (Function.Embedding.refl _)).runFrom
    (net cfg (.deliver i) s) ((T,G),H.first,H.challenge) = _
  by_cases hi : i = 1
  · simp only [net,SenderSim.net,hi,↓reduceIte]
    have hphase : (s.attach T G H).phase = PhaseAt (effective s.setup.write T) s.phase := rfl
    have hfrom : (s.attach T G H).fromSender = s.fromSender := rfl
    rw [hphase,hfrom]
    cases hp : s.phase with
    | start => exact run_first _ s T G H
    | _ =>
      cases hs : s.fromSender with
      | none => rfl
      | some m =>
        simp only [PhaseAt,ProbOracleComp.simulate_map,map_recv]
        apply run_reply
  · simp only [net,SenderSim.net,hi,↓reduceIte]
    rfl

theorem inject_step (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (i : Fin 2) (m : Message P)
    (s : Memory P) (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    Prod.map id stateMap <$> (((withTables keyS cfg).handle (.inr (.inject i m))).run (s,(T,G),H.first,H.challenge)) =
      ProbOracleComp.simulate (wireMap (up _)) (SenderSim.net cfg (.inject i m) (s.attach T G H)) := by
  erw [QMachine.comp_handle_run_below,Functor.map_map]
  change pack <$> ((tab (P := P)).below Empty (Function.Embedding.refl _)).runFrom
    (net cfg (.inject i m) s) ((T,G),H.first,H.challenge) = _
  by_cases hi : i = 0
  · simp only [net,SenderSim.net,hi,↓reduceIte,ProbOracleComp.simulate_map,map_recv]
    exact run_reply _ cfg {s with fromSender := some m} m T G H
  · simp only [net,SenderSim.net,hi,↓reduceIte]
    rfl

end QromOT.BatchOT.FS.SenderReads
