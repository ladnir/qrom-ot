module

public import QromOT.Security.OracleSimulation.Interchange
public import QromOT.Security.OracleSimulation.PatchProtocol

/-! # Passive lattice reduction with two independent oracle backends -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.PassiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive QromOT.BatchOTq
  QromOT.BatchOTq.Sender QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-- The coins of the audited reduction, with both oracle tables held by the backends. -/
structure Coins (H : RowHiding P) where
  n : FirstNonce P
  b : P.Row → ZMod 2
  kc : P.Row → P.KeyCoins
  K : P.Row → ZMod 2 → P.Key
  ρ : P.Seed
  ab : P.OutSeed
  sc : SendCoins P
  tl : P.Row → ZMod 2 → H.Tail
  c : Fin P.n → ZMod 2
  W : P.Check → ZMod 2 → ZMod 2
  U : Fin P.n → ZMod 2 → P.M

def Coins.attach {H : RowHiding P} (c : Coins H) (T : P.Table) (Hb : P.BindTable) :
    Draws P H := ⟨T, Hb, c.n, c.b, c.kc, c.K, c.ρ, c.ab, c.sc, c.tl, c.c, c.W, c.U⟩

/-- The private input to the write adapter after receiving the lattice challenge. -/
structure Writes (P : Params) where
  n : FirstNonce P
  b : P.Row → ZMod 2
  K : P.Row → ZMod 2 → P.Key
  ch : Lattice.Challenge P

def Writes.main (w : Writes P) := passiveWrite w.n w.b w.K w.ch

/-- Classical state used after the first activation. The transcript determines both slots. -/
structure Warm (P : Params) where
  view : PassiveView P
  corr : Option P.Choice
  pad : Option P.Pairs
  σ : Option P.Choice
  msgs : Option P.Pairs
  rph : RPh P
  sph : SPh
  rout : Option (Flight P)
  sout : Option (Flight P)

def Warm.attach (s : Warm P) (T : P.Table) (Hb : P.BindTable) : PSt P :=
  ⟨⟨T, Hb, s.view.f1, s.view.L, s.view.h, s.view.ρ, s.view.tg, true, s.view.ab, s.view.ζ, none⟩,
    s.corr, s.pad, s.σ, s.msgs, s.rph, s.sph, s.rout, s.sout⟩

def Warm.erase (s : PSt P) : Warm P :=
  ⟨⟨s.e.f1, s.e.L, s.e.h, s.e.ρ, s.e.tg, s.e.ab, s.e.ζ⟩, s.corr, s.pad, s.σ, s.msgs,
    s.rph, s.sph, s.rout, s.sout⟩

def Warm.start (v : KeyView P) : Warm P :=
  ⟨v.view, some v.corr, some v.pads, none, none, .start, .wait1, none, none⟩

@[simp] theorem Warm.attach_start (v : KeyView P) (T : P.Table) (Hb : P.BindTable) :
    (Warm.start v).attach T Hb = v.state T Hb := rfl

/-- Interpret an ordinary oracle client at a fixed write through the routed backends. -/
noncomputable def patchCall {V : Type} (w : Writes P) (q : _) :
    ProbOracleComp (QPorts V (RoutedLend P) (RoutedReply P)) (ROPorts P V q) :=
  match q with
  | .inl op => ProbOracleComp.query (spec := QPorts V (RoutedLend P) (RoutedReply P)) (.inl op)
  | .inr ⟨p, e⟩ => Prod.fst <$> ProbOracleComp.simulate
      (wireMap (((Equiv.emptySum Empty _).toEmbedding).trans e))
      (((patchProtocol w.main (fun _ => none)).handle p).run ())

abbrev Ports (P : Params) (V : Type) :=
  QPorts V (Sum.elim (fun _ : KeyQ => Empty) (RoutedLend P)) (KeySpec P ⊕ₒ RoutedReply P)

/-- Execute ordinary protocol queries through the current challenge-dependent writes. -/
noncomputable def patched {V α : Type} (w : Writes P) (p : ProbOracleComp (ROPorts P V) α) :
    ProbOracleComp (Ports P V) α :=
  ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P))
    (ProbOracleComp.simulate (patchCall w) p)

abbrev State (H : RowHiding P) := Coins H ⊕ (Writes P × Warm P)

variable [Nonempty P.Table]

/-- Fetch the game challenge on the first activation and evaluate the finite read program. -/
noncomputable def ready {V : Type} (H : RowHiding P) :
    State H → ProbOracleComp (Ports P V) (Writes P × Warm P)
  | .inl c => do
    let ch ← ProbOracleComp.query (spec := Ports P V)
      (.inr ⟨.inl KeyQ.challenge, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)
    let w : Writes P := ⟨c.n, c.b, c.K, ch⟩
    let v ← patched w (readKeyView dfltTable H c.n c.b c.sc c.ρ c.ab c.tl)
    return (w, Warm.start v)
  | .inr s => pure s

/-- Run the audited protocol's classical transitions on the cached transcript. -/
noncomputable def step (w : Writes P) (q : PIdx P) (s : Warm P) :
    ProbOracleComp (Ports P (Empty ⊕ RLend P q)) (RSpec P q × Warm P) :=
  match q with
  | .inl (i, x) =>
    let y := inputP i x (s.attach dfltTable (fun _ => 0))
    pure (y.1, Warm.erase y.2)
  | .inr (.inl _) => pure (.inl none, s)
  | .inr (.inr (.ro c)) => do
    let _ ← patched w (ProbOracleComp.query (spec := ROPorts P (Empty ⊕ LN P (.ro c)))
      (.inr ⟨c.toPort P, Function.Embedding.inr⟩))
    return (.inr none, s)
  | .inr (.inr (.deliver i)) =>
    (fun r => (.inr r.1, Warm.erase r.2)) <$>
      ProbOracleComp.sample (netC (.deliver i) (s.attach dfltTable (fun _ => 0)))
  | .inr (.inr (.read i)) => pure (.inr (if i = 0 then s.sout else s.rout), s)
  | .inr (.inr (.inject _ _)) => pure (.inr none, s)

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Sample the private draws in their original order. -/
noncomputable def coins (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) : ProbComp (Coins H) := do
  let n ← ProbComp.uniform (FirstNonce P)
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let kc ← samplePi keyS
  let K ← ProbComp.uniform (P.Row → ZMod 2 → P.Key)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  let sc ← sendCoinsS P encS
  let tl ← ProbComp.uniform (P.Row → ZMod 2 → H.Tail)
  let c ← ProbComp.uniform (Fin P.n → ZMod 2)
  let W ← ProbComp.uniform (P.Check → ZMod 2 → ZMod 2)
  let U ← ProbComp.uniform (Fin P.n → ZMod 2 → P.M)
  return ⟨n, b, kc, K, ρ, ab, sc, tl, c, W, U⟩

noncomputable def controller (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) :
    QMachine Empty (Sum.elim (fun _ : KeyQ => Empty) (RoutedLend P)) (KeySpec P ⊕ₒ RoutedReply P)
      (RLend P) (RSpec P) where
  State := State H
  init := Sum.inl <$> coins encS keyS H
  handle q s := do
    let (w, t) ← ready H s
    let (r, t') ← step w q t
    return (r, .inr (w, t'))

noncomputable abbrev withOracle {O : Type} (B : Parallel.Closed O (RoutedLend P) (RoutedReply P))
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P) :=
  (controller encS keyS H).comp (Parallel.keepRight B (fun _ : KeyQ => Empty) (KeySpec P))

noncomputable abbrev compact (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) := withOracle (Parallel.pair (compressedMain P) (compressedBind P)) encS keyS H

noncomputable abbrev table (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) := withOracle (Parallel.pair (tableMain P) (tableBind P)) encS keyS H

/-- Replace both independent backends after closing the reduction against any challenge law. -/
theorem compact_table (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) :
    RunEq ((compact encS keyS H).comp ((keyWorld P law) κ))
      ((table encS keyS H).comp ((keyWorld P law) κ)) :=
  Interchange.reduction_world_congr _ _ (Parallel.congr (main_runEq P) (bind_runEq P))

end QromOT.BatchOTq.Compact.PassiveReduction
