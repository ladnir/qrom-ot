import QromOT.Security.FiatShamir.Sim.World

/-! # Finite oracle reads for the four-round ideal sender simulator -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Sender
open KeyMemory (FourPorts Write core bindRead challengeRead)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev Result (P : Params) := Option (P.OutSeed × SimFin P)

def expand (T : P.Table) : Result P → SenderSim.Answer P
  | none => none
  | some (ab,f) => some ((ab,f.u),fun y => simPairs (T.out y.1) f.D f.ystar f.u y.2)

def data {V : Type} (w : Write P) (cfg : SimConfig P) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :=
  ProbOracleComp.simulate (core (V := V) w)
    (readEval dfltTable (Compact.decisionHeader ρ)
      (fun t => Compact.decisionTags (t.viewAt f.1.1 ρ) ρ k f b)
      (fun t => Compact.decisionData cfg (t.viewAt f.1.1 ρ) k f b ab))

def drawQ {V : Type} (w : Write P) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) : ProbOracleComp (FourPorts P V) (Result P) := do
  let ab ← ProbOracleComp.sample (ProbComp.uniform P.OutSeed)
  let b ← ProbOracleComp.sample (ProbComp.uniform (P.Row → ZMod 2))
  let h ← bindRead f.1
  let ρ ← challengeRead (d,h)
  let v ← data w cfg ρ k f b ab
  if formatsOk f.1 && v.1 then
    let u ← ProbOracleComp.sample (ProbComp.uniform P.Choice)
    return some (ab,⟨u,v.2.1.getD 0,v.2.2⟩)
  else return none

def drawAt (s : SenderSim.Private P) (cfg : SimConfig P) (d : BitVec P.wb) (f : P.Flight4) : ProbComp (Result P) := do
  let ab ← ProbComp.uniform P.OutSeed
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let v := Compact.decisionData cfg (s.T.viewAt f.1.1 (s.H.challenge (d,s.G f.1))) s.k f b ab
  if formatsOk f.1 && v.1 then
    let u ← ProbComp.uniform P.Choice
    return some (ab,⟨u,v.2.1.getD 0,v.2.2⟩)
  else return none

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem drawAt_expand (s : SenderSim.Private P) (cfg : SimConfig P) (d : BitVec P.wb) (f : P.Flight4) :
    expand s.T <$> drawAt s cfg d f = SenderSim.draw cfg s d f := by
  unfold SenderSim.draw drawAt
  rw [map_bind]
  apply congrArg _
  funext ab
  rw [map_bind]
  apply congrArg _
  funext b
  dsimp only [Compact.decisionData]
  split
  · rw [map_bind]
    apply congrArg _
    funext u
    rfl
  · rfl

def effective (w : Write P) (T : P.Table) : P.Table := fun x => (w x).getD (T x)

omit [Nonempty P.OutSeed] in
theorem run_data (O : Type) {L V : Type} (e : (O ⊕ KeyMemory.Reg) ⊕ L ↪ V) (w : Write P)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) (cfg : SimConfig P) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    ((Oracles.tables P).below O e).runFrom (data w cfg ρ k f b ab) ((T,G),H.first,H.challenge) =
      pure (Compact.decisionData cfg ((effective w T).viewAt f.1.1 ρ) k f b ab,((T,G),H.first,H.challenge)) := by
  exact (KeyMemory.run_core _ _ _ _).trans
    (Compact.runFrom_readDecision (KeyMemory.answers O e w T G H) _ cfg ρ k f b ab)

theorem run_drawQ (O : Type) {L V : Type} (e : (O ⊕ KeyMemory.Reg) ⊕ L ↪ V) (w : Write P)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) (cfg : SimConfig P) (s : SenderSim.Private P)
    (ht : s.T = effective w T) (hg : s.G = G) (hh : s.H = H) (d : BitVec P.wb) (f : P.Flight4) :
    let st := ((T,G),H.first,H.challenge)
    ((Oracles.tables P).below O e).runFrom (drawQ w cfg d s.k f) st =
      (fun r => (r,st)) <$> ProbOracleComp.sample (drawAt s cfg d f) := by
  intro st
  let M := (Oracles.tables P).below O e
  have hb : M.runFrom (bindRead f.1) st = pure (G f.1,st) := rfl
  have hc (x : Digests P) : M.runFrom (challengeRead x) st = pure (H.challenge x,st) := rfl
  change M.runFrom _ st = _
  unfold drawQ drawAt
  erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,ProbOracleComp.sample_bind,map_bind]
  apply congrArg _
  funext ab
  erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,ProbOracleComp.sample_bind,map_bind]
  apply congrArg _
  funext b
  erw [Machine.runFrom_bind,hb,pure_bind,Machine.runFrom_bind,hc,pure_bind,
    Machine.runFrom_bind,run_data O e,pure_bind]
  rw [ht,hg,hh]
  dsimp only
  split
  · erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,ProbOracleComp.sample_bind,map_bind]
    rfl
  · rfl

def payloadQ {V : Type} (w : Write P) (fin : SimFin P) (Y : P.Flight6) : ProbOracleComp (FourPorts P V) P.Pairs :=
  ProbOracleComp.simulate (core w) (Compact.SimSender.readPairs fin Y)

omit [Nonempty P.OutSeed] in
theorem run_payloadQ (O : Type) {L V : Type} (e : (O ⊕ KeyMemory.Reg) ⊕ L ↪ V) (w : Write P)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) (fin : SimFin P) (Y : P.Flight6) :
    ((Oracles.tables P).below O e).runFrom (payloadQ w fin Y) ((T,G),H.first,H.challenge) =
      pure (simPairs ((effective w T).out Y.1) fin.D fin.ystar fin.u Y.2,((T,G),H.first,H.challenge)) :=
  (KeyMemory.run_core _ _ _ _).trans (Compact.SimSender.runFrom_readPairs (KeyMemory.answers O e w T G H) fin Y)

open OracleComp (IsQueryBounded IsCostBounded)
omit [Nonempty P.OutSeed] [Nonempty P.Seed] in
theorem payloadQ_bound {V : Type} (w : Write P) (fin : SimFin P) (Y : P.Flight6) :
    IsQueryBounded (payloadQ (V := V) w fin Y) (2 * (2 * P.n)) := by
  apply KeyMemory.core_bound
  unfold Compact.SimSender.readPairs
  have card : (Finset.univ.image (Compact.SimSender.outAddress Y.1 fin)).card ≤ 2 * P.n :=
    Finset.card_image_le.trans (by simp [Nat.mul_comm])
  exact (Compact.readEval_isBounded _ _ _ _ 0 (fun _ => by simp)).mono (by omega)

omit [Nonempty P.Seed] in
theorem drawQ_bound {V : Type} (w : Write P) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    IsQueryBounded (drawQ (V := V) w cfg d k f) (5 + 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)) := by
  let n := 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)
  have hh (ρ : P.Seed) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
      IsQueryBounded (data (V := V) w cfg ρ k f b ab) n :=
    KeyMemory.core_bound w (Compact.readDecision_isBounded _ _ _ _ _ _ _)
  unfold drawQ
  have sample {α : Type} [Fintype α] [Nonempty α] :
      IsQueryBounded (ProbOracleComp.sample (spec := FourPorts P V) (ProbComp.uniform α)) 1 :=
    isQueryBounded_sample (uniform_isQueryBounded _)
  refine (sample.bind (m := n+4) fun ab => ?_).mono (by dsimp [n]; omega)
  refine (sample.bind (m := n+3) fun b => ?_).mono (by omega)
  have hb : IsQueryBounded (bindRead (V := V) f.1) 1 := IsCostBounded.query _
  have hc (h : BitVec P.wb) : IsQueryBounded (challengeRead (V := V) (d,h)) 1 := IsCostBounded.query _
  refine (hb.bind (m := n+2) fun h => ?_).mono (by omega)
  refine ((hc h).bind (m := n+1) fun ρ => ?_).mono (by omega)
  refine (hh ρ b ab).bind (m := 1) fun v => ?_
  split
  · exact sample.bind (m := 0) fun _ => .pure _ _
  · exact .pure _ _

end QromOT.BatchOT.FS.SenderReads
