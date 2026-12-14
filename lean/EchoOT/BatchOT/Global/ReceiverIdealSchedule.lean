import EchoOT.BatchOT.Global.ReceiverIdealExecution
import EchoOT.BatchOT.Global.ReceiverIdealExchange
import EchoOT.BatchOT.Global.ReceiverLocalDelivery
import EchoOT.BatchOT.Global.ReceiverWide

/-! # Classical scheduling of the local delayed receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverIdealSchedule

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FS
open ReceiverIdealExchange FS.ReceiverExchange
open ReceiverIndependentProgramming (zeroExtend_none)

variable {P : Params} {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Seed]

abbrev inner (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  idealWorld (ReceiverCore.denseDelayed encS) κ {1}

abbrev InnerReg := Empty ⊕ Empty
abbrev OuterReg := Empty ⊕ InnerReg
abbrev Dev (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card W) Ref Unit

def wireEq (W : Type) : (W ⊕ InnerReg) ≃ (W ⊕ OuterReg) :=
  Equiv.sumCongr (Equiv.refl W) (Equiv.equivOfIsEmpty _ _)

theorem relabel_wireEq (d : Dev W Ref) :
    relabelState (wireEq W) (d : DeviceState (Wires.card (W ⊕ InnerReg)) Ref Unit) = d := by
  have h := relabelState_zeroExtend (wireEq W) (fun _ => rfl) d
  change relabelState (wireEq W) (zeroExtend d 0) = zeroExtend d 0 at h
  simpa only [zeroExtend_none] using h

omit [Wires W] in
theorem innerPlacement (e : Empty ↪ W) {L : Type} (f : L ↪ Empty ⊕ Empty) :
    (resolve (O := InnerReg) (f.trans (Function.Embedding.ofIsEmpty : Empty ⊕ Empty ↪ W))).trans
      (wireEq W).toEmbedding = innerWires (resolve (O := OuterReg) e) f := by
  ext v
  rcases v with (v | v) | v
  · exact v.elim
  · exact v.elim
  · exact (f v).elim Empty.elim Empty.elim

private abbrev belowInner (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W) :=
  (inner encS κ).below Empty (resolve (O := OuterReg) e)

private def closeInner (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (q : QOp (Empty ⊕ Empty) ⊕ (Σ i, RLend P i ↪ Empty ⊕ Empty)) :
    (inner encS κ).State × Dev W Ref →
      PMF (QPorts (Empty ⊕ Empty) (RLend P) (RSpec P) q × ((inner encS κ).State × Dev W Ref)) :=
  fun (s,d) =>
    (ProbOracleComp.runWith (closedHandler (W ⊕ OuterReg)) (((belowInner encS κ e).handle q).run s) d).map
      (fun ((v,s'),d') => (v,s',d'))

omit [Nonempty P.Seed] in
/-- The outer adapter's extra empty register has no device effect. -/
private theorem closeInner_net (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (q : NetQ P) (f : LN P q ↪ Empty ⊕ Empty) (s : (inner encS κ).State) (d : Dev W Ref) :
    closeInner encS κ e (.inr ⟨.inr (.inr q),f⟩) (s,d) =
      QMachine.closedCall (inner encS κ) W Ref
        (.inr ⟨.inr (.inr q),f.trans (Function.Embedding.ofIsEmpty : Empty ⊕ Empty ↪ W)⟩) (s,d) := by
  erw [QMachine.closedCall_inr]
  unfold closeInner
  dsimp only
  erw [QMachine.below_handle_inr (inner encS κ) Empty (resolve (O := OuterReg) e) (.inr (.inr q)) f s]
  have he := innerPlacement e f
  erw [← he,← simulate_wireMap_wireMap]
  let Y := ProbOracleComp.simulate
    (wireMap (resolve (O := InnerReg) (f.trans (Function.Embedding.ofIsEmpty : Empty ⊕ Empty ↪ W))))
    (((inner encS κ).handle (.inr (.inr q))).run s)
  change (ProbOracleComp.runWith (closedHandler (W ⊕ OuterReg))
    (ProbOracleComp.simulate (wireMap (wireEq W).toEmbedding) Y) d).map _ = _
  have h := runWith_closedHandler_wireMap (wireEq W) Y
    (d : DeviceState (Wires.card (W ⊕ InnerReg)) Ref Unit)
  rw [relabel_wireEq] at h
  rw [← h,PMF.map_comp]
  apply congrArg (fun m => (ProbOracleComp.runWith (closedHandler (W ⊕ InnerReg)) Y d).map m)
  funext t
  rcases t with ⟨⟨v,s'⟩,d'⟩
  change (v,s',relabelState (wireEq W) d') = _
  rw [relabel_wireEq]


private def track (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) (d : Dev W Ref)
    (r : NetR P × ReceiverCore.Memory P × BatchState P) :
    RoutedNetR (OTOutput P.Output) (NetR P) × ((inner encS 0).State × Dev W Ref) :=
  (.inr r.1,(ReceiverLocalDelivery.rep encS T r.2.1,r.2.2),d)

omit [Nonempty P.Seed] in
set_option maxHeartbeats 1500000 in
private theorem closeInner_inject (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (d : Dev W Ref) (hs : ReceiverCore.valid s)
    (κ : ℕ) (e : Empty ↪ W) (f : Flight P) :
    closeInner encS κ e (.inr ⟨.inr (.inr (.inject 1 f)),(Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
        ((ReceiverLocalDelivery.rep encS T s,ot),d) =
      (ReceiverIdeal.send encS T s ot f).map (track encS T d) := by
  let emb : LN P (.inject 1 f) ↪ W :=
    (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty).trans Function.Embedding.ofIsEmpty
  erw [closeInner_net encS κ e (.inject 1 f) (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)]
  have hh := ReceiverHost.step κ ({1} : Finset (Fin 2)) (ReceiverCore.denseDelayed encS)
    (fun _ _ => rfl) (.inr ⟨.inr (.inr (.inject 1 f)),emb⟩) (ReceiverLocalDelivery.rep encS T s) ot d
  let v := ReceiverLocalDelivery.rep encS T s
  have hn : (((ReceiverCore.denseDelayed encS).handle (.inr (.inject 1 f))).run v) =
      Prod.map (.inr (α := Option (OTOutput P.Output))) id <$>
        ReceiverCore.delayedSend {v with rOut := some f} f := by
    change ReceiverCore.delayedNet (.inject 1 f) v = _
    rw [ReceiverCore.delayedNet_msgs _ _ (by intro g h; cases h)]
    rfl
  erw [ReceiverHost.encode,ProbOracleComp.runWith_query,ReceiverHost.action,hn,
    ProbOracleComp.runWith_map] at hh
  have hi := ReceiverLocalDelivery.inject encS T s hs f κ (.inject 1 f) emb ot d
  erw [← hi] at hh
  have hp := congrArg (PMF.map (fun (r,m,b,d') => (r,(m,b),d'))) hh
  simp only [PMF.map_comp] at hp
  have idmap : ((fun (r,m,b,d') => (r,(m,b),d')) ∘ (fun (r,(m,b),d') => (r,m,b,d'))) =
      (id : RoutedNetR (OTOutput P.Output) (NetR P) × ((inner encS κ).State × Dev W Ref) → _) := by
    funext ⟨r,⟨m,b⟩,d'⟩; rfl
  erw [idmap,PMF.map_id] at hp
  exact hp

omit [Nonempty P.Seed] in
set_option maxHeartbeats 1500000 in
private theorem closeInner_read (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (d : Dev W Ref)
    (κ : ℕ) (e : Empty ↪ W) :
    closeInner encS κ e (.inr ⟨.inr (.inr (.read 0)),(Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
        ((ReceiverLocalDelivery.rep encS T s,ot),d) =
      PMF.pure (Sum.inr s.out,(ReceiverLocalDelivery.rep encS T s,ot),d) := by
  let emb : LN P (.read 0) ↪ W :=
    (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty).trans Function.Embedding.ofIsEmpty
  erw [closeInner_net encS κ e (.read 0) (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)]
  have h : (((inner encS κ).handle (.inr (.inr (.read 0)))).run
      (ReceiverLocalDelivery.rep encS T s,ot)) = pure (.inr s.out,(ReceiverLocalDelivery.rep encS T s,ot)) := by
    have hn (v : Sim.SimState P (Glue.rowsPart P encS)) :
        (((ReceiverCore.denseDelayed encS).handle (.inr (.read 0))).run v) = pure (.inr v.out,v) := by
      change ReceiverCore.delayedNet (.read 0) v = _
      rw [ReceiverCore.delayedNet_msgs _ _ (by intro g h; cases h)]
      rfl
    erw [QMachine.comp_handle_run_below,QMachine.liftRight_handle_inr]
    erw [hn,ProbOracleComp.simulate_pure,Machine.runFrom_pure,map_pure]
    rfl
  exact ReceiverIdealExecution.closedParty (inner encS κ) (.inr (.inr (.read 0))) emb _ _ _ d h


private def closeExchange (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (f : Flight P) (s : (inner encS κ).State × Dev W Ref) :
    PMF (NetR P × ((inner encS κ).State × Dev W Ref)) :=
  ProbOracleComp.runWith (closeInner encS κ e) (ProbOracleComp.simulate
    (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
    (injectCall (V := Empty ⊕ Empty) f)) s

private def repState (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) (d : Dev W Ref) :
    ReceiverCore.Memory P × BatchState P → (inner encS 0).State × Dev W Ref :=
  fun (s,ot) => ((ReceiverLocalDelivery.rep encS T s,ot),d)

omit [Nonempty P.Seed] in
private theorem closeExchange_call (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (T : FixedTables.Tables P) (f : Flight P) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (d : Dev W Ref) (hs : ReceiverCore.valid s) :
    closeExchange encS κ e f (repState encS T d (s,ot)) =
      (ReceiverIdealExchange.inject encS T f (s,ot)).map (Prod.map id (repState encS T d)) := by
  unfold closeExchange injectCall wireCall
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,ProbOracleComp.simulate_pure]
  erw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    closeInner_inject encS T s ot d hs κ e f,PMF.bind_map]
  change _ = (ReceiverIdeal.send encS T s ot f).map _
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext t
  rcases t with ⟨r,m,b⟩
  dsimp only [Function.comp_apply,track]
  erw [ProbOracleComp.runWith_pure]
  rfl

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem first_reply (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (k : P.Flight1)
    {r : NetR P × ReceiverCore.Memory P × BatchState P}
    (h : r ∈ (ReceiverIdeal.send encS T s ot (.f1 k)).support) (hs : ReceiverCore.valid s) :
    ReceiverCore.valid r.2.1 := by
  cases hp : s.phase
  all_goals simp only [ReceiverIdeal.send,ReceiverCore.send,hp,ProbOracleComp.runWith_pure,
    PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff,ReceiverCore.valid] at h hs
  all_goals cases h
  all_goals exact hs

omit [Nonempty P.Seed] in
private theorem closeExchange_eval (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (T : FixedTables.Tables P) (m : FS.Message P) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (d : Dev W Ref) (hs : ReceiverCore.valid s) :
    ProbOracleComp.runWith (closeExchange encS κ e) (exchange ⟨T.first,T.challenge⟩ m)
        (repState encS T d (s,ot)) =
      (ReceiverIdeal.process encS T s ot m).map (Prod.map id (repState encS T d)) := by
  rw [← exchange_send encS T s ot m]
  unfold exchange
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_query,closeExchange_call encS κ e T _ s ot d hs,
    PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro t ht
  rcases t with ⟨r,s',ot'⟩
  dsimp only [Function.comp_apply,Prod.map_apply,id_eq]
  cases m with
  | keys k =>
    cases r with
    | none => erw [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_pure,PMF.pure_map]; rfl
    | some r =>
      cases r with
      | f2 h =>
        simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
        have hh := first_reply encS T s ot k ht hs
        rw [closeExchange_call encS κ e T _ s' ot' d hh,PMF.bind_map,PMF.map_bind]
        apply congrArg (PMF.bind _)
        funext x
        rcases x with ⟨r,m,b⟩
        dsimp only [Function.comp_apply,Prod.map_apply,id_eq]
        erw [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        rfl
      | f1 | f3 | f4 | f5 | f6 =>
        erw [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        rfl
  | correction | response | payload =>
    erw [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
    rfl


private def evalAdapter (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (Y : ProbOracleComp (Ports P (Empty ⊕ Empty)) α) (s : (inner encS κ).State) (d : Dev W Ref) :
    PMF (α × ((inner encS κ).State × Dev W Ref)) :=
  ProbOracleComp.runWith (closeInner encS κ e)
    (ProbOracleComp.simulate (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) Y) (s,d)

omit [Nonempty P.Seed] in
private theorem evalAdapter_process (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (T : FixedTables.Tables P) (m : FS.Message P) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (d : Dev W Ref) (hs : ReceiverCore.valid s) (mail : Option (FS.Message P)) :
    evalAdapter encS κ e (process ⟨⟨T.first,T.challenge⟩,mail⟩ m) (ReceiverLocalDelivery.rep encS T s,ot) d =
      (ReceiverIdeal.process encS T s ot m).map
        (fun (r,u,b) => ((.inr r,⟨⟨T.first,T.challenge⟩,mail⟩),repState encS T d (u,b))) := by
  unfold evalAdapter process
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_simulate,
    ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_simulate]
  change ((ProbOracleComp.runWith (closeExchange encS κ e) (exchange ⟨T.first,T.challenge⟩ m)
    (repState encS T d (s,ot))).bind _) = _
  rw [closeExchange_eval encS κ e T m s ot d hs,PMF.bind_map,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext v
  rcases v with ⟨r,u,b⟩
  dsimp only [Function.comp_apply,Prod.map_apply,id_eq]
  erw [ProbOracleComp.runWith_pure]

set_option maxHeartbeats 1300000 in
omit [Nonempty P.Seed] in
private theorem evalAdapter_read (encS : ProbComp P.EncCoins) (κ : ℕ) (e : Empty ↪ W)
    (T : FixedTables.Tables P) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (d : Dev W Ref) (mail : Option (FS.Message P)) :
    evalAdapter encS κ e (net (.read 0) ⟨⟨T.first,T.challenge⟩,mail⟩)
        (ReceiverLocalDelivery.rep encS T s,ot) d =
      PMF.pure ((.inr (s.out.bind FS.ReceiverExchange.decode),⟨⟨T.first,T.challenge⟩,mail⟩),
        repState encS T d (s,ot)) := by
  unfold evalAdapter net wireCall
  simp only [↓reduceIte,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_query,ProbOracleComp.runWith_bind]
  have h : liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
      (R := InnerSpec P) (LR := InnerL P)
      (.inr ⟨.inr (.read 0),(Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩) =
      ProbOracleComp.query (spec := QPorts (Empty ⊕ Empty) (RLend P) (RSpec P))
        (.inr ⟨.inr (.inr (.read 0)),(Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩) := rfl
  erw [h,ProbOracleComp.runWith_query]
  erw [closeInner_read encS T s ot d κ e,PMF.pure_bind,ProbOracleComp.runWith_pure,PMF.pure_bind,
    ProbOracleComp.runWith_pure]
  rfl


open ReceiverFSContext (ClassicalQuery)

def nativeLend (q : ClassicalQuery P) (e : Empty ↪ W) : FS.lend P q.native ↪ W := by
  cases q <;> exact e

def nativeCode (q : ClassicalQuery P) (s : FS.ReceiverExchange.Local P) :
    ProbOracleComp (Ports P (Empty ⊕ Empty)) (OuterRep P × FS.ReceiverExchange.Local P) := by
  cases q with
  | deliver i => exact net (.deliver i) s
  | read i => exact net (.read i) s
  | inject i m => exact net (.inject i m) s

abbrev dense (encS : ProbComp P.EncCoins) (κ : ℕ) := (withAdapter (P := P)).comp (inner encS κ)

private abbrev LocalState (encS : ProbComp P.EncCoins) :=
  FS.ReceiverExchange.Local P × Sim.SimState P (Glue.rowsPart P encS) × BatchState P

def rep (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) (s : ReceiverIdeal.Data P) : LocalState encS :=
  (⟨⟨T.first,T.challenge⟩,s.1.inbox⟩,ReceiverLocalDelivery.rep encS T s.1.core,s.2)

set_option maxHeartbeats 2000000 in
private theorem closed_adapter (encS : ProbComp P.EncCoins) (κ : ℕ) (q : ClassicalQuery P) (e : Empty ↪ W)
    (s : LocalState encS) (d : Dev W Ref) :
    QMachine.closedCall (dense encS κ) W Ref (.inr ⟨.inr (.inr q.native),nativeLend q e⟩) (s,d) =
      (evalAdapter encS κ e (nativeCode q s.1) s.2 d).map
        (fun ((v,s'),t,d') => (v,(s',t),d')) := by
  let M := dense encS κ
  have hh := QMachine.host_comp_handle_inr (withAdapter (P := P)) (inner encS κ) W
    (.inr (.inr q.native)) (nativeLend q e) s
  have h₀ : (((M.host W).handle (.inr ⟨.inr (.inr q.native),nativeLend q e⟩)).run s) =
      (fun ((r,a),b) => (r,a,b)) <$>
        (belowInner encS κ e).runFrom
          (ProbOracleComp.simulate (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
            (nativeCode q s.1)) s.2 := by
    cases q <;> exact hh
  change (ProbOracleComp.runWith (closedHandler (W ⊕ OuterReg))
    (((M.host W).handle (.inr ⟨.inr (.inr q.native),nativeLend q e⟩)).run s) d).map _ = _
  erw [h₀,ProbOracleComp.runWith_map,Machine.runWith_runFrom,PMF.map_comp,PMF.map_comp]
  rfl

def schedule : ClassicalQuery P → ReceiverRuntime.Schedule P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m


private def relink (encS : ProbComp P.EncCoins)
    (x : (OuterRep P × FS.ReceiverExchange.Local P) × (inner encS 0).State × Dev W Ref) :
    OuterRep P × LocalState encS × Dev W Ref :=
  -- Preserve the complete placed device and associate the two machine states.
  (x.1.1,(x.1.2,x.2.1),x.2.2)

omit [Nonempty P.Seed] in
private theorem mapped_process (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (κ : ℕ) (e : Empty ↪ W) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (x : FS.Message P) (mail : Option (FS.Message P)) (d : Dev W Ref) (hs : ReceiverCore.valid m.core) :
    (evalAdapter encS κ e (process ⟨⟨T.first,T.challenge⟩,mail⟩ x)
      (ReceiverLocalDelivery.rep encS T m.core,ot) d).map (relink encS) =
      ((ReceiverIdeal.process encS T m.core ot x).map
        (fun (r,t,b) => (r,(⟨t,mail⟩ : ReceiverRuntime.Memory P),b))).map
        (fun (r,s) => (Sum.inr r,rep encS T s,d)) := by
  have h := congrArg (PMF.map (relink encS)) (evalAdapter_process encS κ e T x m.core ot d hs mail)
  rw [PMF.map_comp] at h
  rw [PMF.map_comp]
  exact h

set_option maxHeartbeats 2600000 in
/-- Every classical FS scheduling command in the actual local model keeps
the full state and device of the receiver ideal controller. -/
theorem closed_schedule (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) (κ : ℕ)
    (q : ClassicalQuery P) (e : Empty ↪ W) (s : ReceiverIdeal.Data P) (d : Dev W Ref)
    (hs : ReceiverCore.valid s.1.core) :
    QMachine.closedCall (dense encS κ) W Ref (.inr ⟨.inr (.inr q.native),nativeLend q e⟩) (rep encS T s,d) =
      (ReceiverIdeal.classical encS T (schedule q) s).map
        (fun (r,t) => (Sum.inr r,rep encS T t,d)) := by
  rcases s with ⟨m,ot⟩
  erw [closed_adapter encS κ q e (rep encS T (m,ot)) d]
  cases q with
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none =>
        simp only [rep,nativeCode,net,hi,ite_true,hm,evalAdapter,ProbOracleComp.simulate_pure,
          ProbOracleComp.runWith_pure,schedule,ReceiverIdeal.classical,PMF.pure_map]
      | some x =>
        simp only [rep,nativeCode,net,hi,ite_true,hm,schedule,ReceiverIdeal.classical]
        have h := mapped_process encS T κ e m ot x (some x) d hs
        exact h
    · simp only [rep,nativeCode,net,hi,ite_false,evalAdapter,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,schedule,ReceiverIdeal.classical,PMF.pure_map]
  | inject i x =>
    by_cases hi : i = 1
    · subst i
      simp only [rep,nativeCode,net,schedule,ReceiverIdeal.classical,ite_true]
      exact mapped_process encS T κ e m ot x (some x) d hs
    · have hz : i = 0 := by rcases fin_two_cases i with rfl | rfl; rfl; contradiction
      subst i
      have hzero : (0 : Fin 2) ≠ 1 := by decide
      simp only [rep,nativeCode,net,hzero,ite_false,evalAdapter,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,schedule,ReceiverIdeal.classical,PMF.pure_map]
  | read i =>
    by_cases hi : i = 0
    · subst i
      change (evalAdapter encS κ e (net (.read 0) ⟨⟨T.first,T.challenge⟩,m.inbox⟩)
        (ReceiverLocalDelivery.rep encS T m.core,ot) d).map _ = _
      erw [evalAdapter_read encS κ e T m.core ot d m.inbox,PMF.pure_map]
      simp only [schedule,ReceiverIdeal.classical,ite_true,PMF.pure_map]
      rfl
    · simp only [rep,nativeCode,net,hi,ite_false,evalAdapter,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,schedule,ReceiverIdeal.classical,PMF.pure_map]

end EchoOT.BatchOT.Global.ReceiverIdealSchedule
