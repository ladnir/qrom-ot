module

public import QromOT.Security.OracleSimulation.KeyOracle
public import QromOT.Security.OracleSimulation.Interchange

/-!
# The active lattice reduction with three routed oracles

The challenge is fetched on the first activation. A flight-two message processed in the
receiver's waiting phase enables the new check-seed slice. Retrying the message cannot
refresh it again. All later receiver computations use the ordinary honest receiver's
finite-read program.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

structure Coins (P : Params) where
  n : FirstNonce P
  b : P.Row → ZMod 2
  k : P.Row × ZMod 2 → P.KeyCoins
  ρ : P.Seed
  ab : P.OutSeed

def Coins.recv (c : Coins P) : RecvCoins P :=
  (⟨c.n, c.b, c.k, c.ρ, c.ab, 0⟩ : SimCoins P).recv

structure Warm (P : Params) where
  ch : Lattice.Challenge P
  recv : QromOT.BatchOTq.RState P
  sout : Option (Flight P)
  refreshed : Bool

def Warm.start (c : Coins P) (ch : Lattice.Challenge P) : Warm P :=
  ⟨ch, ⟨c.recv, none, .start, none⟩, none, false⟩

def Warm.slice (c : Coins P) (s : Warm P) (x : P.Addr) : Bool :=
  s.refreshed && decide (Params.seedOf x = some c.ρ)

abbrev Ports (P : Params) (V : Type) :=
  QPorts V (Sum.elim (fun _ : KeyQ => Empty) (TripleLend P)) (KeySpec P ⊕ₒ TripleReply P)

noncomputable def routeCall {V : Type} (c : Coins P) (s : Warm P) (q : _) :
    ProbOracleComp (QPorts V (TripleLend P) (TripleReply P)) (ROPorts P V q) :=
  match q with
  | .inl op => ProbOracleComp.query (spec := QPorts V (TripleLend P) (TripleReply P)) (.inl op)
  | .inr ⟨p, e⟩ => Prod.fst <$> ProbOracleComp.simulate
      (wireMap (((Equiv.emptySum Empty _).toEmbedding).trans e))
      (((refreshProtocol (s.slice c) (activeWrite c.n c.b c.k s.ch)).handle p).run ())

noncomputable def routed {V α : Type} (c : Coins P) (s : Warm P)
    (p : ProbOracleComp (ROPorts P V) α) : ProbOracleComp (Ports P V) α :=
  ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P))
    (ProbOracleComp.simulate (routeCall c s) p)

variable [Nonempty P.Table]

noncomputable def receiveFlight {V : Type} (c : Coins P) (s : Warm P) (m : Flight P) :
    ProbOracleComp (Ports P V) (Option (Flight P) × Warm P) := do
  let (r, recv) ← routed c s (receiverOnQ s.recv m)
  let refreshed := match s.recv.phase, m with
    | .wait2, .f2 _ => true
    | _, _ => s.refreshed
  return (r, {s with recv, refreshed})

noncomputable def step (c : Coins P) (s : Warm P) (q : RIdx P) :
    ProbOracleComp (Ports P (Empty ⊕ RLend P q)) (RSpec P q × Warm P) :=
  match q with
  | .inl (i, x) => if i = 0 then pure (none, s) else
      let (r, recv) := receiverInput x s.recv
      pure (r, {s with recv})
  | .inr (.inl _) => pure (.inl none, s)
  | .inr (.inr (.ro o)) => do
      let _ ← routed c s (ProbOracleComp.query (spec := ROPorts P (Empty ⊕ LN P (.ro o)))
        (.inr ⟨o.toPort P, Function.Embedding.inr⟩))
      return (.inr none, s)
  | .inr (.inr (.read i)) => pure (.inr (if i = 0 then s.sout else s.recv.out), s)
  | .inr (.inr (.inject i m)) =>
      if i = 0 then (fun r => (.inr r.1, r.2)) <$> receiveFlight c {s with sout := some m} m
      else pure (.inr none, s)
  | .inr (.inr (.deliver i)) =>
      if i = 1 then
        match s.recv.phase with
        | .start =>
          let f := some (.f1 (firstFlight c.n))
          pure (.inr f, {s with recv := {s.recv with phase := .wait2, out := f}})
        | _ => match s.sout with
          | some m => (fun r => (.inr r.1, r.2)) <$> receiveFlight c s m
          | none => pure (.inr none, s)
      else pure (.inr none, s)

variable [Nonempty P.Seed] [Nonempty P.OutSeed]

noncomputable def coins (keyS : ProbComp P.KeyCoins) : ProbComp (Coins P) := do
  let n ← ProbComp.uniform (FirstNonce P)
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let k ← samplePi keyS
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  return ⟨n, b, k, ρ, ab⟩

noncomputable def controller (keyS : ProbComp P.KeyCoins) :
    QMachine Empty (Sum.elim (fun _ : KeyQ => Empty) (TripleLend P)) (KeySpec P ⊕ₒ TripleReply P)
      (RLend P) (RSpec P) where
  State := Coins P × Option (Warm P)
  init := (fun c => (c, none)) <$> coins keyS
  handle q := fun (c, t) => do
    let s ← match t with
      | some warm => pure warm
      | none => do
        let ch ← ProbOracleComp.query (spec := Ports P (Empty ⊕ RLend P q))
          (.inr ⟨.inl KeyQ.challenge, (Function.Embedding.ofIsEmpty : Empty ↪ _)⟩)
        pure (Warm.start c ch)
    let (r, s') ← step c s q
    return (r, (c, some s'))

noncomputable abbrev withOracle {O : Type} (B : Parallel.Closed O (TripleLend P) (TripleReply P))
    (keyS : ProbComp P.KeyCoins) :=
  (controller keyS).comp (Parallel.keepRight B (fun _ : KeyQ => Empty) (KeySpec P))

noncomputable abbrev compact (keyS : ProbComp P.KeyCoins) := withOracle (tripleCompressed P) keyS
noncomputable abbrev table (keyS : ProbComp P.KeyCoins) := withOracle (tripleTables P) keyS

/-- Replace all three oracles, retaining the same external key world and arbitrary caller. -/
theorem compact_table (keyS : ProbComp P.KeyCoins) (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) :
    RunEq ((compact keyS).comp ((keyWorld P law) κ)) ((table keyS).comp ((keyWorld P law) κ)) :=
  Interchange.reduction_world_congr _ _ triple_run

end QromOT.BatchOTq.Compact.ActiveReduction
