import QromOT.Security.FiatShamir.Passive.Reads

/-! # State correspondence for the passive simulator -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open ReceiverExchange (InnerL InnerSpec OuterRep)
open PassiveExchange (Prefix Ready ReadyWith Stage)
variable {P : Params} [Nonempty P.Seed]

abbrev TabState (P : Params) := (P.Flight1 → BitVec P.wb) × Unit × (Digests P → P.Seed)
abbrev TabReg := Empty ⊕ Empty ⊕ Empty ⊕ Empty
abbrev below {L W : Type} (e : TabReg ⊕ L ↪ W) := (tab (P := P)).below Empty e
abbrev up (L : Type) := (Equiv.sumCongr (Equiv.equivOfIsEmpty Empty TabReg) (Equiv.refl L)).toEmbedding

def attach (t : TabState P) (s : Small P) : Ready P :=
  ⟨⟨t.1,ChallengePatch.patched s.hashes t.2.2⟩,s.prefixData,s.stage,s.fromSender,s.fromReceiver⟩

def stateMap (s : Cache P × TabState P) : PassiveExchange.Cache P :=
  match s.1 with
  | none => .fresh ⟨s.2.1,s.2.2.2⟩
  | some r => .ready (attach s.2 r)

def smallAt (t : TabState P) : Option (Prefix P) → Small P
  | none => ⟨none,none,.keys,none,none⟩
  | some p => ⟨some ((t.1 p.keys,p.digest),p.challenge),some p,.keys,none,none⟩

omit [Nonempty P.Seed] in
theorem attach_initial (t : TabState P) (p : Option (Prefix P)) :
    attach t (smallAt t p) = PassiveExchange.install ⟨t.1,t.2.2⟩ p := by
  cases p with
  | none => rfl
  | some p =>
    unfold attach smallAt PassiveExchange.install PassiveExchange.conditioned
    rw [ChallengePatch.patched_some]
    rfl

theorem init_map : (PassiveExchange.adapter (P := P)).init.eval = (withTables (P := P)).init.eval.map stateMap := by
  simp only [withTables,controller,QMachine.comp,tab,Compact.Parallel.keepRight,tables,
    ChallengePatch.fused,ChallengePatch.eager,ChallengePatch.controller,
    Compact.Parallel.pair,PassiveExchange.adapter,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]
  simp only [PMF.map_bind,PMF.pure_map]
  conv_rhs => rw [PMF.bind_comm]
  rfl

theorem run_inner {L W α : Type} (e : TabReg ⊕ L ↪ W) (p : ProbOracleComp (ReceiverExchange.Ports P (Empty ⊕ L)) α)
    (t : TabState P) : (below e).runFrom (inner p) t =
      (fun x => (x,t)) <$> ProbOracleComp.simulate (wireMap (compWires.trans e)) p := by
  unfold inner
  induction p using ProbOracleComp.induction with
  | pure => rfl
  | sample_bind n k ih =>
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,Machine.runFrom_bind,
      Machine.runFrom_sample,bind_map_left,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,map_bind]
    exact congrArg _ (funext ih)
  | query_bind q k ih =>
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,Machine.runFrom_bind,
      ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,map_bind]
    have h : (below e).runFrom (pass q) t =
        (fun x => (x,t)) <$> wireMap (compWires.trans e) q := by
      rcases q with ⟨_,_,op⟩ | ⟨i,w⟩
      · cases op <;> rfl
      · rfl
    erw [h,bind_map_left]
    exact congrArg _ (funext ih)

theorem run_install {L W : Type} (e : TabReg ⊕ L ↪ W) (p : Option (Prefix P)) (t : TabState P) :
    (below e).runFrom (install p) t = pure (smallAt t p,t) := by
  cases p <;> rfl

def prepareAt {V : Type} (t : TabState P) : Cache P → ProbOracleComp (ReceiverExchange.Ports P V) (Small P)
  | some s => pure s
  | none => smallAt t <$> PassiveExchange.fetch PassiveExchange.deliverCall

theorem run_prepare {L W : Type} (e : TabReg ⊕ L ↪ W) (c : Cache P) (t : TabState P) :
    (below e).runFrom (prepare c) t =
      (fun x => (x,t)) <$> ProbOracleComp.simulate (wireMap (compWires.trans e)) (prepareAt t c) := by
  cases c with
  | some s => rfl
  | none =>
    erw [prepare,prepareAt,Machine.runFrom_bind,run_inner,bind_map_left,ProbOracleComp.simulate_map,Functor.map_map]
    rw [← bind_pure_comp]
    apply congrArg _
    funext p
    exact run_install e p t

omit [Nonempty P.Seed] in
theorem delivery_map {V : Type} (t : TabState P) (i : Fin 2) (s : Small P) :
    Prod.map id (attach t) <$> PassiveExchange.deliveryWith (PassiveExchange.deliverCall (V := V)) i s =
      PassiveExchange.deliveryWith PassiveExchange.deliverCall i (attach t s) := by
  obtain ⟨patch,p,stage,os,or'⟩ := s
  cases p with
  | none => rfl
  | some p =>
    cases stage with
    | keys => rcases fin_two_cases i with rfl|rfl <;> rfl
    | response => rcases fin_two_cases i with rfl|rfl <;> rfl
    | rest =>
      unfold PassiveExchange.deliveryWith
      erw [map_bind]
      apply congrArg _
      funext f
      cases h : f.bind ReceiverExchange.decode with
      | none => rfl
      | some m => rcases fin_two_cases i with rfl|rfl <;> rfl


def packReady {α : Type} (v : (α × Small P) × TabState P) := (v.1.1,attach v.2 v.1.2)

private theorem placement (L : Type) : (compWires : Empty ⊕ L ↪ TabReg ⊕ L).trans (Function.Embedding.refl _) = up L := by
  ext x
  cases x with
  | inl x => exact x.elim
  | inr x => rfl

private theorem inner_map {L α : Type} (t : TabState P) (p : ProbOracleComp (ReceiverExchange.Ports P (Empty ⊕ L)) (α × Small P)) :
    packReady <$> (below (L := L) (Function.Embedding.refl _)).runFrom (inner p) t =
      ProbOracleComp.simulate (wireMap (up L)) (Prod.map id (attach t) <$> p) := by
  erw [run_inner,Functor.map_map,ProbOracleComp.simulate_map,placement]
  rfl

theorem run_net (q : Query P) (r : Small P) (t : TabState P) :
    packReady <$> (below (L := lend P q) (Function.Embedding.refl _)).runFrom (net q r) t =
      ProbOracleComp.simulate (wireMap (up _)) (PassiveExchange.net q (attach t r)) := by
  cases q with
  | deliver i => exact (inner_map t _).trans (congrArg (ProbOracleComp.simulate (wireMap (up _))) (delivery_map t i r))
  | inject | read => rfl
  | main | bind =>
    unfold net PassiveExchange.net
    erw [inner_map]
    congr 1
  | first =>
    let e : Fin (bits P.Flight1 + P.wb) ↪ TabReg ⊕ Fin (bits P.Flight1 + P.wb) := Function.Embedding.inr
    change (do
      let _ ← ProbOracleComp.query (spec := ReceiverExchange.Ports P _)
        (.inl ⟨_,e,.unitary (xorGate (typedTableAnswer (Oracles.firstEnc P) (routedAddr (decode P.Flight1)
          (fun _ => false)) t.1))⟩)
      pure ((Sum.inr none : OuterRep P),attach t r)) = _
    rw [Oracles.firstGate]
    rfl
  | challenge => rfl

private theorem finish {L α : Type} (q : ProbOracleComp (Ports P (Empty ⊕ L)) (α × Small P)) (t : TabState P) :
    (fun x : (α × Cache P) × TabState P => (x.1.1,stateMap (x.1.2,x.2))) <$>
      (below (L := L) (Function.Embedding.refl _)).runFrom ((fun a => (a.1,some a.2)) <$> q) t =
    (fun a => (a.1,PassiveExchange.Cache.ready a.2)) <$> (packReady <$> (below (L := L) (Function.Embedding.refl _)).runFrom q t) := by
  erw [Machine.runFrom_map,Functor.map_map,Functor.map_map]
  rfl

theorem cached_step (q : Query P) (c : Cache P) (t : TabState P) :
    (fun x : (OuterRep P × Cache P) × TabState P => (x.1.1,stateMap (x.1.2,x.2))) <$>
      (below (L := lend P q) (Function.Embedding.refl _)).runFrom (cached q c) t =
      ProbOracleComp.simulate (wireMap (up _)) (PassiveExchange.cachedNet q (stateMap (c,t))) := by
  let e := up (lend P q)
  let tail (s : Small P) := (fun a => (a.1,PassiveExchange.Cache.ready a.2)) <$>
    ProbOracleComp.simulate (wireMap e) (PassiveExchange.net q (attach t s))
  have after (s : Small P) :
      (fun x : (OuterRep P × Cache P) × TabState P => (x.1.1,stateMap (x.1.2,x.2))) <$>
        (below (L := lend P q) (Function.Embedding.refl _)).runFrom (do
          let (a,r) ← net q s
          pure (a,some r)) t = tail s := by
    have pair : (do let (a,r) ← net q s; pure (a,some r)) = (fun a => (a.1,some a.2)) <$> net q s := by
      rw [← bind_pure_comp]
    erw [pair,finish,run_net]
  have old (r : Ready P) :
      ProbOracleComp.simulate (wireMap e) (do
        let (a,s) ← PassiveExchange.net q r
        pure (a,PassiveExchange.Cache.ready s)) =
        (fun a => (a.1,PassiveExchange.Cache.ready a.2)) <$> ProbOracleComp.simulate (wireMap e) (PassiveExchange.net q r) := by
    erw [ProbOracleComp.simulate_bind,← bind_pure_comp]
    apply congrArg _
    funext x
    cases x
    rfl
  erw [cached,Machine.runFrom_bind,run_prepare,bind_map_left,map_bind,placement]
  cases c with
  | some s =>
    erw [prepareAt,ProbOracleComp.simulate_pure,pure_bind,PassiveExchange.cachedNet,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure,pure_bind,old]
    exact after s
  | none =>
    conv_rhs => unfold PassiveExchange.cachedNet; erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_map,bind_map_left]
    conv_lhs => erw [prepareAt,ProbOracleComp.simulate_map,bind_map_left]
    apply congrArg _
    funext p
    erw [old,← attach_initial t p]
    exact after (smallAt t p)

theorem step (q : _) (s : (withTables (P := P)).State) :
    Prod.map id stateMap <$> (withTables.handle q).run s =
      ProbOracleComp.simulate (wireMap (up _)) ((PassiveExchange.adapter.handle q).run (stateMap s)) := by
  rcases q with p|q
  · rfl
  · erw [QMachine.comp_handle_run_below,Functor.map_map]
    exact cached_step q s.1 s.2

theorem world {OF ι : Type} [Wires OF] {LP EP : ι → Type}
    (K : Compact.Parallel.Closed OF (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) :
    Compact.RunEq ((withCompressed.liftRight LP EP).comp K) (((PassiveExchange.adapter (P := P)).liftRight LP EP).comp K) := by
  have ht : Compact.RunEq ((withTables.liftRight LP EP).comp K) (((PassiveExchange.adapter (P := P)).liftRight LP EP).comp K) :=
    Compact.liftRight_comp_run_map LP EP (Equiv.equivOfIsEmpty Empty TabReg) PassiveExchange.adapter
      (withTables (P := P)) K stateMap init_map step
  intro W Ref α _ _ _ Z ψ
  exact (switch K Z ψ).trans (ht Z ψ)

end QromOT.BatchOT.FS.PassiveReads
