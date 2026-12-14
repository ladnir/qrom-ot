import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Sim.Controller

/-! # Corrupt-sender simulator transitions inside the ideal OT execution -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Receiver.Sim (FLend FSpec FQ FRep noWires)
open KeyMemory (FourPorts)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed]

abbrev Shared (P : Params) := (P.Table × P.BindTable) × (P.Flight1 → BitVec P.wb) × (Digests P → P.Seed)
abbrev tab := Compact.Parallel.keepRight (Oracles.tables P) (FLend P) (FSpec P)
abbrev Reg := Empty ⊕ KeyMemory.Reg
variable {L W : Type} (e : Reg ⊕ L ↪ W)

private theorem liftStep (q : _) (st : Shared P) :
    ((tab (P := P)).below Empty e).runFrom (liftImports (FLend P) (FSpec P) q) st =
      ProbOracleComp.simulate (deviceAt (Function.Embedding.refl W))
        ((((Oracles.tables P).below Empty e).handle q).run st) := by
  rcases q with op | ⟨((q | q) | (q | q)),emb⟩
  · rfl
  all_goals cases q <;> rfl

theorem run_lift {α : Type} (p : ProbOracleComp (FourPorts P (Empty ⊕ L)) α) (st : Shared P) :
    ((tab (P := P)).below Empty e).runFrom (lift p) st =
      ProbOracleComp.simulate (deviceAt (Function.Embedding.refl W))
        (((Oracles.tables P).below Empty e).runFrom p st) := by
  have h := Machine.runFrom_simulate_left ((tab (P := P)).below Empty e) ((Oracles.tables P).below Empty e)
    id (liftImports (FLend P) (FSpec P)) (deviceAt (Function.Embedding.refl W))
    (fun q s => by
      change _ = Prod.map id id <$> _
      erw [Prod.map_id,id_map]
      exact liftStep e q s) p st
  erw [Prod.map_id,id_map] at h
  exact h

private theorem idealStep (a : FQ P) (st : Shared P) :
    ((tab (P := P)).below Empty e).runFrom (ideal (V := Empty ⊕ L) a) st =
      (fun x => (x,st)) <$> Receiver.Sim.callF (V := W) a := by
  erw [ideal,Machine.runFrom_query,QMachine.below_handle_inr]
  change ProbOracleComp.simulate (wireMap _) ((fun v => (v,st)) <$>
    ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P)) (.inr ⟨a,Function.Embedding.inr⟩)) = _
  erw [ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,wireMap_inr]
  congr 3
  apply congrArg (fun l : FLend P a ↪ W => (⟨a,l⟩ : Σ q, FLend P q ↪ W))
  cases a <;> apply Subsingleton.elim

variable [Nonempty P.OutSeed]
theorem run_recv (cfg : SimConfig P) (s : Memory P) (m : Message P) (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    let st : Shared P := ((T,G),H.first,H.challenge)
    let pack (r : (Option (Message P) × Memory P) × Shared P) :=
      (r.1.1,r.1.2.attach r.2.1.1 r.2.1.2 ⟨r.2.2.1,r.2.2.2⟩)
    pack <$> ((tab (P := P)).below Empty e).runFrom (recv cfg s m) st =
      SenderSim.recv (V := W) cfg (s.attach T G H) m := by
  intro st pack
  let B := (tab (P := P)).below Empty e
  have funCall (a : FQ P) := idealStep e a st
  have payload (fin : Sender.SimFin P) (Y : P.Flight6) :
      B.runFrom (lift (V := Empty ⊕ L) (payloadQ s.setup.write fin Y)) st =
        pure (simPairs ((effective s.setup.write T).out Y.1) fin.D fin.ystar fin.u Y.2,st) := by
    erw [run_lift,run_payloadQ Empty e _ T G H,ProbOracleComp.simulate_pure]
    rfl
  have draw (d : BitVec P.wb) (f : P.Flight4) :
      B.runFrom (lift (V := Empty ⊕ L) (drawQ s.setup.write cfg d (Function.curry s.setup.k) f)) st =
        (fun r => (r,st)) <$> ProbOracleComp.sample (drawAt (s.attach T G H) cfg d f) := by
    erw [run_lift,run_drawQ Empty e _ T G H cfg (s.attach T G H) rfl rfl rfl,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_sample]
    rfl
  change pack <$> B.runFrom _ st = _
  have hphase : (s.attach T G H).phase = PhaseAt (effective s.setup.write T) s.phase := rfl
  cases hp : s.phase <;> cases m <;> simp only [recv,SenderSim.recv,hphase,hp,PhaseAt] <;> try rfl
  case checking.response d f =>
    erw [Machine.runFrom_bind,funCall,bind_map_left,map_bind]
    apply congrArg _
    funext status
    dsimp only
    by_cases hr : Sender.SimS.recvReady status = true
    · simp only [hr,ite_true]
      erw [Machine.runFrom_bind,draw d f,bind_map_left,map_bind,← drawAt_expand,ProbOracleComp.sample_map,bind_map_left]
      apply congrArg _
      funext r
      cases r with
      | none =>
        erw [Machine.runFrom_bind,funCall,bind_map_left,map_bind]
        apply congrArg _
        funext _
        rfl
      | some v =>
        rcases v with ⟨ab,fin⟩
        rfl
    · simp only [hr]
      rfl
  case waiting.payload fin Y =>
    erw [Machine.runFrom_bind,payload,pure_bind,Machine.runFrom_bind,funCall,bind_map_left,map_bind]
    apply congrArg _
    funext a
    erw [Machine.runFrom_bind,funCall,bind_map_left,map_bind]
    rfl

end QromOT.BatchOT.FS.SenderReads
