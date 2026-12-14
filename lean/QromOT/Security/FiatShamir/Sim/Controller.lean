import QromOT.Security.FiatShamir.Sim.Setup

/-! # The corrupt-sender controller with four imported random oracles -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open Receiver.Sim (FLend FSpec FQ FRep noWires)
open ReceiverExchange (OuterRep)
open KeyMemory (FourL FourR FourPorts)
variable {P : Params}

abbrev Ports (P : Params) (W : Type) := QPorts W (Sum.elim (FLend P) (FourL P)) (FSpec P ⊕ₒ FourR P)

def lift {V α : Type} (p : ProbOracleComp (FourPorts P V) α) : ProbOracleComp (Ports P V) α :=
  ProbOracleComp.simulate (liftImports (FLend P) (FSpec P)) p

def ideal {V : Type} (a : FQ P) : ProbOracleComp (Ports P V) (FRep P) :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inl a,noWires a⟩)

inductive Stage (P : Params) | start | checking (d : BitVec P.wb) | waiting (fin : Sender.SimFin P) | done

structure Memory (P : Params) where
  setup : Setup P
  phase : Stage P := .start
  fromSender : Option (Message P) := none
  fromReceiver : Option (Message P) := none

def PhaseAt (T : P.Table) : Stage P → SenderSim.Phase P
  | .start => .start
  | .checking d => .checking d
  | .waiting fin => .waiting (fun y => simPairs (T.out y.1) fin.D fin.ystar fin.u y.2)
  | .done => .done

def Memory.attach (s : Memory P) (T : P.Table) (G : P.BindTable) (H : Hashes P) : SenderSim.Private P :=
  {s.setup.attach T G H with
    phase := PhaseAt (effective s.setup.write T) s.phase
    fromSender := s.fromSender
    fromReceiver := s.fromReceiver}

def record (s : Memory P) : Result P → Option (Message P) × Memory P
  | none => (none,{s with phase := .done})
  | some (ab,fin) => let o := some (Message.correction (ab,fin.u))
                     (o,{s with phase := .waiting fin,fromReceiver := o})

theorem record_attach (s : Memory P) (T : P.Table) (G : P.BindTable) (H : Hashes P) (r : Result P) :
    Prod.map id (fun v : Memory P => v.attach T G H) (record s r) =
      SenderSim.record (s.attach T G H) (expand (effective s.setup.write T) r) := by
  rcases r with _ | ⟨ab,fin⟩ <;> rfl

variable [Nonempty P.Table] [Nonempty P.OutSeed]
def recv {V : Type} (cfg : SimConfig P) (s : Memory P) (m : Message P) :
    ProbOracleComp (Ports P V) (Option (Message P) × Memory P) := do
  match s.phase,m with
  | .checking d,.response f =>
    let status ← ideal (.inr .query)
    if Sender.SimS.recvReady status then
      let r ← lift (drawQ s.setup.write cfg d (Function.curry s.setup.k) f)
      if r.isNone then
        let _ ← ideal (.inr .abort)
        return record s r
      else return record s r
    else return (none,s)
  | .waiting fin,.payload Y =>
    let msgs ← lift (payloadQ s.setup.write fin Y)
    let _ ← ideal (.inl (0,.send msgs))
    let _ ← ideal (.inr .deliver)
    return (none,{s with phase := .done})
  | _,_ => return (none,s)

def first {V : Type} (s : Memory P) : ProbOracleComp (Ports P V) (OuterRep P × Memory P) := do
  let keys := firstFlight s.setup.n
  let d ← lift (KeyMemory.firstRead keys)
  let o := some (Message.keys keys)
  return (.inr o,{s with phase := .checking d,fromReceiver := o})

def net (cfg : SimConfig P) : (q : Query P) → Memory P →
    ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Memory P)
  | .deliver i,s => if i = 1 then match s.phase,s.fromSender with
    | .start,_ => first s
    | _,some m => Prod.map .inr id <$> recv cfg s m
    | _,none => pure (.inr none,s)
    else pure (.inr none,s)
  | .inject i m,s => if i = 0 then Prod.map .inr id <$> recv cfg {s with fromSender := some m} m
                     else pure (.inr none,s)
  | .read i,s => pure (.inr (if i = 0 then s.fromSender else s.fromReceiver),s)
  | .main,s => do
    let _ ← lift (KeyMemory.core s.setup.write (.inr ⟨.mainQuery,Function.Embedding.inr⟩))
    return (.inr none,s)
  | .bind,s => do
    let _ ← lift (KeyMemory.core s.setup.write (.inr ⟨.bindQuery,Function.Embedding.inr⟩))
    return (.inr none,s)
  | .first,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr ⟨.inr (.inr (.inl (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)
  | .challenge,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr ⟨.inr (.inr (.inr (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)

variable [Nonempty P.RowPub]
def controller (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) : SimWorld.controller P (FourL P) (FourR P) where
  State := Memory P
  init := (fun s => ({setup := s} : Memory P)) <$> Setup.sample keyS
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => net cfg q

variable [Nonempty P.Seed]
abbrev withTables (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  (controller keyS cfg).comp (Compact.Parallel.keepRight (Oracles.tables P) (FLend P) (FSpec P))
abbrev withCompressed (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  (controller keyS cfg).comp (Compact.Parallel.keepRight (Oracles.compressed P) (FLend P) (FSpec P))

theorem switchBackend (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (SimWorld.world (withCompressed keyS cfg) κ C) (SimWorld.world (withTables keyS cfg) κ C) :=
  SimWorld.world_congr _ (Oracles.four_run P) κ C

open OracleComp (IsQueryBounded IsCostBounded)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.RowPub] [Nonempty P.OutSeed] in
private theorem lift_bound {V α : Type} {p : ProbOracleComp (FourPorts P V) α} {n : ℕ}
    (h : IsQueryBounded p n) : IsQueryBounded (lift p) n := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples _ h
  rintro (op | ⟨q,e⟩) <;> exact IsCostBounded.query _

def activation (P : Params) := max
  (7 + 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)) (2 * (2 * P.n) + 2)

omit [Nonempty P.Seed] [Nonempty P.RowPub] in
theorem recv_bound {V : Type} (cfg : SimConfig P) (s : Memory P) (m : Message P) :
    IsQueryBounded (recv (V := V) cfg s m) (activation P) := by
  let words := (Fintype.card P.Row + 1) * Fintype.card P.Check
  cases h : s.phase <;> cases m <;> simp only [recv,h] <;> try exact .pure _ _
  · rename_i d f
    apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    have hst : IsQueryBounded (ideal (V := V) (P := P) (.inr .query)) 1 := IsCostBounded.query _
    refine (hst.bind (m := 6 + 2*(3+words)) fun status => ?_).mono (by dsimp [words]; omega)
    split
    · refine ((lift_bound (drawQ_bound s.setup.write cfg d (Function.curry s.setup.k) f)).bind (m := 1) fun r => ?_).mono (by dsimp [words]; omega)
      split
      · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  · apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    exact (lift_bound (payloadQ_bound _ _ _)).bind (m := 2) fun _ =>
      (IsCostBounded.query _).bind (m := 1) fun _ => (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

omit [Nonempty P.Seed] in
theorem controller_bound (keyS : ProbComp P.KeyCoins) {ck : ℕ} (hk : IsQueryBounded keyS ck) (cfg : SimConfig P) :
    (controller keyS cfg).IsBounded (max (Fintype.card (P.Row × ZMod 2) * ck + 2) (activation P)) := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr ?_, ?_⟩
  · apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    exact ((uniform_isQueryBounded _).bind fun _ => (samplePi_isQueryBounded hk).bind fun _ =>
      (uniform_isQueryBounded _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)
  · rintro (i | q) s
    · exact .pure _ _
    apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    have big : 2 ≤ activation P := (show 2 ≤ 2 * (2 * P.n) + 2 by omega).trans (Nat.le_max_right _ _)
    cases q with
    | read => exact .pure _ _
    | deliver i =>
      rcases fin_two_cases i with rfl | rfl
      · exact .pure _ _
      · cases h : s.phase <;> cases g : s.fromSender <;> simp only [controller,StateT.run,net,h,g,↓reduceIte] <;>
          first | exact .pure _ _ | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_bound _ _ _) |
            exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)
    | inject i m =>
      rcases fin_two_cases i with rfl | rfl
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_bound _ _ _)
      · exact .pure _ _
    | main =>
      apply IsCostBounded.mono (n := 2) _ big
      apply IsCostBounded.bind (m := 0) (n := 2)
      · apply lift_bound
        unfold KeyMemory.core
        exact (IsCostBounded.query _).bind (m := 1) fun _ => IsCostBounded.query _
      · intro; exact .pure _ _
    | bind | first | challenge =>
      exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)

end QromOT.BatchOT.FS.SenderReads
