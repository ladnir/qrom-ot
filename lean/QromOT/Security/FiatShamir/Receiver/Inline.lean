import QromOT.Security.FiatShamir.Receiver.Reads

/-! # Inlining the two FS oracles beside an arbitrary interactive receiver service -/
noncomputable section
namespace QromOT.BatchOT.FS.ExtraReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open ReceiverExchange (InnerL InnerSpec OuterRep)
variable {P : Params} [Nonempty P.Seed]
abbrev Pair (P : Params) := (P.Flight1 → BitVec P.wb) × (Digests P → P.Seed)
abbrev below {L W : Type} (e : Reg ⊕ L ↪ W) := (tab (P := P)).below Empty e

theorem run_wire {L W : Type} (e : Reg ⊕ L ↪ W) (q : NetQ P) (w : LN P q ↪ Empty ⊕ L) (st : Pair P) :
    (below e).runFrom (wireCall q w) st =
      (fun r => (r,st)) <$> ReceiverExchange.wireCall q (w.trans (compWires.trans e)) := by
  have h : (below e).runFrom (ProbOracleComp.query (spec := Ports P _) (.inr ⟨.inl (.inr q),w⟩)) st =
      (fun r => (r,st)) <$> ProbOracleComp.query (spec := ReceiverExchange.Ports P W)
        (.inr ⟨.inr q,w.trans (compWires.trans e)⟩) := by
    erw [Machine.runFrom_query,QMachine.below_handle_inr]
    change ProbOracleComp.simulate (wireMap _) ((fun r => (r,st)) <$>
      ProbOracleComp.query (spec := ReceiverExchange.Ports P _) (.inr ⟨.inr q,Function.Embedding.inr⟩)) = _
    erw [ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,wireMap_inr]
    congr 3
  erw [wireCall,ReceiverExchange.wireCall,Machine.runFrom_bind,h,bind_map_left,map_bind]
  apply congrArg _
  funext a
  cases a <;> rfl

theorem run_process {L W : Type} (e : Reg ⊕ L ↪ W) (H : Hashes P) (m : Message P) :
    (below e).runFrom (Receiver.process m) (H.first,H.challenge) =
      (fun r => (r,(H.first,H.challenge))) <$> ProbOracleComp.simulate (ReceiverExchange.injectCall (V := W))
        (ReceiverExchange.exchange H m) := by
  let st : Pair P := (H.first,H.challenge)
  have inj (f : Flight P) : (below e).runFrom (inject f) st =
      (fun r => (r,st)) <$> ReceiverExchange.injectCall (V := W) f := by
    unfold inject ReceiverExchange.injectCall
    erw [run_wire]
    congr 2
    apply Subsingleton.elim
  have rd (K : P.Flight1) : (below e).runFrom (firstRead K) st = pure (H.first K,st) := rfl
  have rc (x : Digests P) : (below e).runFrom (challengeRead x) st = pure (H.challenge x,st) := rfl
  erw [Receiver.process,ReceiverExchange.exchange,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
    Machine.runFrom_bind,inj,bind_map_left,map_bind]
  apply congrArg _
  funext r
  cases m <;> cases r <;> try rfl
  rename_i f
  cases f <;> try rfl
  erw [Machine.runFrom_bind,rd,pure_bind,Machine.runFrom_bind,rc,pure_bind,Machine.runFrom_bind,
    inj,bind_map_left,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,map_bind]
  rfl


abbrev up (L : Type) := (Equiv.sumCongr (Equiv.equivOfIsEmpty Empty Reg) (Equiv.refl L)).toEmbedding

omit [Nonempty P.Seed] in
private theorem map_inject {V W : Type} (e : V ↪ W) (f : Flight P) :
    ProbOracleComp.simulate (wireMap e) (ReceiverExchange.injectCall (V := V) f) =
      ReceiverExchange.injectCall (V := W) f := by
  unfold ReceiverExchange.injectCall ReceiverExchange.wireCall
  erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,wireMap_inr]
  have he : (Function.Embedding.ofIsEmpty : Empty ↪ V).trans e = Function.Embedding.ofIsEmpty := Subsingleton.elim _ _
  erw [he]
  apply congrArg _
  funext a
  cases a <;> rfl

omit [Nonempty P.Seed] in
private theorem map_exchange {V W : Type} (e : V ↪ W) (H : Hashes P) (m : Message P) :
    ProbOracleComp.simulate (wireMap e) (ProbOracleComp.simulate (ReceiverExchange.injectCall (V := V))
      (ReceiverExchange.exchange H m)) =
    ProbOracleComp.simulate (ReceiverExchange.injectCall (V := W)) (ReceiverExchange.exchange H m) := by
  rw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun h => ProbOracleComp.simulate h (ReceiverExchange.exchange H m))
  funext f
  exact map_inject e f

namespace Receiver
abbrev withTables := (controller P).comp (tab (P := P))
abbrev withCompressed := (controller P).comp (backend (P := P))
def stateMap (s : Mail P × Pair P) : ReceiverExchange.Local P := ⟨⟨s.2.1,s.2.2⟩,s.1⟩

theorem init_map : (ReceiverExchange.adapter (P := P)).init.eval = (withTables (P := P)).init.eval.map stateMap := by
  simp only [withTables,controller,QMachine.comp,tab,Compact.Parallel.keepRight,Oracles.twoTables,
    Compact.Parallel.pair,ReceiverExchange.adapter, ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]
  simp only [PMF.map_bind,PMF.pure_map]
  conv_rhs => rw [PMF.bind_comm]
  rfl

theorem reply_step {L : Type} (s : Mail P) (H : Hashes P) (m : Message P) :
    (fun x : (OuterRep P × Mail P) × Pair P => (x.1.1,stateMap (x.1.2,x.2))) <$>
      (below (L := L) (Function.Embedding.refl _)).runFrom (reply s m) (H.first,H.challenge) =
    ProbOracleComp.simulate (wireMap (up L)) (ReceiverExchange.process ⟨H,s⟩ m) := by
  conv_rhs => unfold ReceiverExchange.process; rw [ProbOracleComp.simulate_bind]; erw [map_exchange (up L) H m]
  erw [reply,Machine.runFrom_map,run_process,Functor.map_map,Functor.map_map]
  rw [← bind_pure_comp]
  rfl

set_option maxHeartbeats 1000000 in
theorem step (q : _) (st : (withTables (P := P)).State) :
    Prod.map id stateMap <$> (withTables.handle q).run st =
      ProbOracleComp.simulate (wireMap (up _)) ((ReceiverExchange.adapter.handle q).run (stateMap st)) := by
  obtain ⟨s,F,H⟩ := st
  rcases q with p | q
  · rfl
  cases q with
  | inject i m =>
    rcases fin_two_cases i with rfl|rfl
    · rfl
    · erw [QMachine.comp_handle_run_below,Functor.map_map]
      exact reply_step (some m) ⟨F,H⟩ m
  | deliver i =>
    rcases fin_two_cases i with rfl|rfl
    · cases s with
      | none => rfl
      | some m =>
        erw [QMachine.comp_handle_run_below,Functor.map_map]
        exact reply_step (some m) ⟨F,H⟩ m
    · rfl
  | read i =>
    rcases fin_two_cases i with rfl|rfl
    · erw [QMachine.comp_handle_run_below,Functor.map_map]
      change _ <$> (below (L := Empty) (Function.Embedding.refl _)).runFrom
        (do let f ← wireCall (.read 0) (Function.Embedding.ofIsEmpty (α := Empty))
            pure ((.inr (f.bind ReceiverExchange.decode) : OuterRep P),s)) (F,H) =
          ProbOracleComp.simulate (wireMap (up Empty)) (do
            let f ← ReceiverExchange.wireCall (.read 0) (Function.Embedding.ofIsEmpty (α := Empty))
            pure ((.inr (f.bind ReceiverExchange.decode) : OuterRep P),stateMap (s,F,H)))
      erw [Machine.runFrom_bind,run_wire,bind_map_left,map_bind]
      conv_rhs => rw [ProbOracleComp.simulate_bind]; unfold ReceiverExchange.wireCall; erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,wireMap_inr]
      unfold ReceiverExchange.wireCall
      erw [bind_assoc,bind_assoc]
      apply congrArg₂ Bind.bind
      · congr 3
        ext x
        exact (x : Empty).elim
      · funext a
        cases a <;> rfl
    · rfl
  | main | bind => rfl
  | first =>
    let e : Fin (bits P.Flight1 + P.wb) ↪ Reg ⊕ Fin (bits P.Flight1 + P.wb) := Function.Embedding.inr
    change (do
      let _ ← ProbOracleComp.query (spec := ReceiverExchange.Ports P _)
        (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Oracles.firstEnc P)
          (routedAddr (decode P.Flight1) (fun _ => false)) F))⟩)
      pure ((.inr none : OuterRep P),stateMap (s,F,H))) = _
    rw [Oracles.firstGate]
    rfl
  | challenge =>
    let e : Fin (bits (Digests P) + bits P.Seed) ↪ Reg ⊕ Fin (bits (Digests P) + bits P.Seed) := Function.Embedding.inr
    change (do
      let _ ← ProbOracleComp.query (spec := ReceiverExchange.Ports P _)
        (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Oracles.seedEnc P)
          (routedAddr (decode (Digests P)) (fun _ => false)) H))⟩)
      pure ((.inr none : OuterRep P),stateMap (s,F,H))) = _
    rw [Oracles.challengeGate]
    rfl


/-- This identity also holds when the interactive service is the ideal OT and its simulator. -/
theorem world {OF ι : Type} [Wires OF] {LP EP : ι → Type}
    (K : Compact.Parallel.Closed OF (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) :
    Compact.RunEq ((withCompressed.liftRight LP EP).comp K) (((ReceiverExchange.adapter (P := P)).liftRight LP EP).comp K) := by
  have ht : Compact.RunEq ((withTables.liftRight LP EP).comp K) (((ReceiverExchange.adapter (P := P)).liftRight LP EP).comp K) := Compact.liftRight_comp_run_map LP EP (Equiv.equivOfIsEmpty Empty Reg) ReceiverExchange.adapter
    (withTables (P := P)) K stateMap init_map step
  intro W Ref α _ _ _ Z ψ
  exact (switch (controller P) K Z ψ).trans (ht Z ψ)


set_option maxHeartbeats 1600000 in
theorem execution {Q R : Type} {LA : ℕ → Q → Type} {O : ℕ → Type} [∀ κ, Wires (O κ)]
    (A : SenderSim.RealAdv P Q R LA) (S : (κ : ℕ) → Finset (Fin 2) → BatchOTq.Simulator P (O κ))
    (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (qExecMachine (Compact.idealProtocol P)
      (SimWorld.attach A (fun k c => withCompressed.comp (S k c))) κ C)
      (qExecMachine (Compact.idealProtocol P) (Final.idealAdvC (ReceiverExchange.interactiveAdversary A) S) κ C) := by
  intro W Ref α _ _ _ Z ψ
  let party := partySpec 2 (BatchInput P) (OTOutput P.Output)
  let F := (BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C
  let A' := (A κ C).liftRight (LP P) party
  let B := (withCompressed (P := P)).liftRight (LP P) party
  let D := (ReceiverExchange.adapter (P := P)).liftRight (LP P) party
  let I := (S κ C).liftRight (LP P) party
  change (((((A κ C).comp (withCompressed.comp (S κ C))).liftRight _ _).comp F).run Z ψ) =
    ((((((A κ C).comp ReceiverExchange.adapter).comp (S κ C)).liftRight _ _).comp F).run Z ψ)
  rw [QMachine.liftRight_comp _ _ (A κ C) (withCompressed.comp (S κ C)),
    QMachine.liftRight_comp _ _ withCompressed (S κ C),
    QMachine.liftRight_comp _ _ ((A κ C).comp ReceiverExchange.adapter) (S κ C),
    QMachine.liftRight_comp _ _ (A κ C) ReceiverExchange.adapter]
  change (((A'.comp (B.comp I)).comp F).run Z ψ) = ((((A'.comp D).comp I).comp F).run Z ψ)
  have h : Compact.RunEq ((B.comp I).comp F) (D.comp (I.comp F)) := fun Y σ =>
    (QMachine.run_comp_assoc B I F Y σ).trans (world (I.comp F) Y σ)
  exact (QMachine.run_comp_assoc A' (B.comp I) F Z ψ).trans <|
    (Compact.RunEq.comp h A' Z ψ).trans <| (QMachine.run_comp_assoc A' D (I.comp F) Z ψ).symm.trans
      (QMachine.run_comp_assoc (A'.comp D) I F Z ψ).symm

end Receiver

end QromOT.BatchOT.FS.ExtraReads
