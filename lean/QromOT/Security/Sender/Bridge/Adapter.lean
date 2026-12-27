module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.Sender.Hash
public import QromOT.Security.Sender.Bridge.FullReply

/-!
# The packet hash over stream 1's oracles: the adapters

The packet oracles (`TableOracle`, `ExtractableOracle`, and their `forget`) export the ports
`HiddenPort X n`, lending `HiddenPort.Lend a n`. The corrupt-sender hybrids call the packet hash
through `HashQ P` (plan D7). This file puts the first behind the second, for the instance

* `X = P.Packet`, `n = P.wb`, `a = bits P.Packet`, `addr = decode P.Packet`;
* a read replies a string `Fin P.wb → Bool`, which the packet hash reads as a `BitVec P.wb`
  through `bitVecEquiv P.wb`; the target of `extract` is translated the other way.

The adapters keep the machine's state, register and initial law: an activation of `adapt H f` is
the activation of `H` at the translated port, with its reply mapped by `f`. A program against the
adapted machine is the translated program against `H` (`runFrom_adapt`, `run_adapt`,
`runState_adapt`), the analogue of `run_mapReply`, and the translation keeps every port budget
whose cost does not grow (`isCostBounded_liftHash`).

The cslib machines need a linear order on the addresses; it only decides which address `extract`
returns among several hits. `P.Packet` has none, so `packetOrder` lifts the order of `Fin` along
`Fintype.equivFin`. It is a local instance in this directory; `extractableHash P` and
`tableHash P` name the two oracles at the instance, so that no client needs the order.

## Main definitions

* `toPort`, `fullReply`, `blindReply`: the ports and the replies.
* `adapt`, `hashOf`, `hashOfBlind`: the adapted machines.
* `hashCall`, `liftHash`: the translated program.
* `hashCost`, `hashReadCost`: the budgets of the packet-hash interface.
* `packetOrder`, `extractableHash`, `tableHash`: the instance.

## Main results

* `hashLend_eq`: the lent wires agree.
* `runFrom_adapt`, `run_adapt`, `runState_adapt`: the program form.
* `isCostBounded_liftHash`, `isCostBounded_liftHash_cost`, `isCostBounded_liftHash_readCost`:
  the budgets carry over.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {P : Params}

/-! ### Ports and replies -/

/-- **The port of stream 1's oracles behind a packet-hash port**: `query` and `read p` are the
same, and the target of `extract` is read as a string. -/
def toPort : HashQ P → HiddenPort P.Packet P.wb
  | .query => .ro (.query fun _ => false)
  | .read p => .ro (.read p)
  | .extract t => .extract (bitVecEquiv P.wb t)

/-- **The lent wires agree**: a packet-hash port lends what its oracle port lends. -/
theorem hashLend_eq (q : HashQ P) :
    HashLend P q = HiddenPort.Lend (bits P.Packet) P.wb (toPort q) := by
  cases q <;> rfl

/-- **The replies of the packet hash, from the oracle's**: a read is read as a `BitVec`, and the
extracted address passes through. -/
def fullReply : (q : HashQ P) → AddressReply (toPort q) → HashSpec P q
  | .query => fun u => u
  | .read _ => (bitVecEquiv P.wb).symm
  | .extract _ => fun e => e

/-- **The replies of the packet hash, from a blind oracle's**: a read is read as a `BitVec`, and
`extract` replies `none`. -/
def blindReply : (q : HashQ P) → HiddenPort.Reply (toPort q) → HashSpec P q
  | .query => fun u => u
  | .read _ => (bitVecEquiv P.wb).symm
  | .extract _ => fun _ => none

/-! ### The adapted machines -/

section Adapt

variable {O : Type} {Rp : HiddenPort P.Packet P.wb → Type}

/-- **A machine with stream 1's ports, behind the packet-hash ports**: the same state, initial law
and register; the activation of `q` is the activation of `toPort q`, with its reply mapped by
`f q`. -/
abbrev adapt (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) Rp)
    (f : (q : HashQ P) → Rp (toPort q) → HashSpec P q) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P) where
  State := H.State
  init := H.init
  handle
    | .query => fun s => (fun x => (f .query x.1, x.2)) <$> (H.handle (.ro (.query fun _ => false))).run s
    | .read p => fun s => (fun x => (f (.read p) x.1, x.2)) <$> (H.handle (.ro (.read p))).run s
    | .extract t => fun s =>
        (fun x => (f (.extract t) x.1, x.2)) <$> (H.handle (.extract (bitVecEquiv P.wb t))).run s

/-- **A packet-hash call, as a call of stream 1's ports**: the call of `toPort q` on the same
wires, with its reply mapped by `f q`. -/
def hashCall (f : (q : HashQ P) → Rp (toPort q) → HashSpec P q) {W : Type} :
    (q : QOp W ⊕ (Σ q : HashQ P, HashLend P q ↪ W)) →
      ProbOracleComp (QPorts W (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) Rp)
        ((HashPorts P W) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W (HiddenPort.Lend (bits P.Packet) P.wb) Rp)
      (.inl op)
  | .inr ⟨.query, e⟩ => f .query <$>
      ProbOracleComp.query (spec := QPorts W (HiddenPort.Lend (bits P.Packet) P.wb) Rp)
        (.inr ⟨.ro (.query fun _ => false), e⟩)
  | .inr ⟨.read p, e⟩ => f (.read p) <$>
      ProbOracleComp.query (spec := QPorts W (HiddenPort.Lend (bits P.Packet) P.wb) Rp)
        (.inr ⟨.ro (.read p), e⟩)
  | .inr ⟨.extract t, e⟩ => f (.extract t) <$>
      ProbOracleComp.query (spec := QPorts W (HiddenPort.Lend (bits P.Packet) P.wb) Rp)
        (.inr ⟨.extract (bitVecEquiv P.wb t), e⟩)

/-- **The translated program**: a program of the packet-hash client, whose calls go to stream 1's
ports through `hashCall f`. -/
def liftHash (f : (q : HashQ P) → Rp (toPort q) → HashSpec P q) {W α : Type}
    (Y : ProbOracleComp (HashPorts P W) α) :
    ProbOracleComp (QPorts W (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) Rp) α :=
  ProbOracleComp.simulate (hashCall f) Y

variable (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) Rp)
  (f : (q : HashQ P) → Rp (toPort q) → HashSpec P q)

/-- **The program form, from every state**: a program against the adapted machine is the
translated program against the machine. -/
theorem runFrom_adapt {W α : Type} (Y : ProbOracleComp (HashPorts P W) α) (s : H.State) :
    ((adapt H f).host W).runFrom Y s = (H.host W).runFrom (liftHash f Y) s := by
  have h := Machine.runFrom_simulate_left (H.host W) ((adapt H f).host W) id (hashCall f)
    (fun i => ProbOracleComp.query i) (fun q s => ?_) Y s
  · rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map] at h
    exact h.symm
  · rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
    rcases q with op | ⟨q, e⟩
    · exact Machine.runFrom_query _ _ _
    · cases q with
      | query =>
        refine (Machine.runFrom_map _ _ _ _).trans ?_
        erw [Machine.runFrom_query]
        change _ = ProbOracleComp.simulate (wireMap (resolve e))
          ((fun x => (f .query x.1, x.2)) <$> (H.handle (.ro (.query fun _ => false))).run s)
        rw [ProbOracleComp.simulate_map]
        rfl
      | read p =>
        refine (Machine.runFrom_map _ _ _ _).trans ?_
        erw [Machine.runFrom_query]
        change _ = ProbOracleComp.simulate (wireMap (resolve e))
          ((fun x => (f (.read p) x.1, x.2)) <$> (H.handle (.ro (.read p))).run s)
        rw [ProbOracleComp.simulate_map]
        rfl
      | extract t =>
        refine (Machine.runFrom_map _ _ _ _).trans ?_
        erw [Machine.runFrom_query]
        change _ = ProbOracleComp.simulate (wireMap (resolve e))
          ((fun x => (f (.extract t) x.1, x.2)) <$>
            (H.handle (.extract (bitVecEquiv P.wb t))).run s)
        rw [ProbOracleComp.simulate_map]
        rfl

variable {WZ α : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The program form of `run`**: running a program against the adapted machine is running the
translated program against the machine, on the same state type. -/
theorem run_adapt (Y : ProbOracleComp (HashPorts P WZ) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (adapt H f).run Y ρ = H.run (liftHash f Y) ρ := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (fun Y => PMF.map Prod.fst (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (Prod.fst <$> Y) (zeroExtend ρ (Wires.card O)))) (runFrom_adapt H f Y s)

/-- **The program form of `runState`**: the same, with the final state, on the same state type. -/
theorem runState_adapt (Y : ProbOracleComp (HashPorts P WZ) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (adapt H f).runState Y ρ = H.runState (liftHash f Y) ρ := by
  rw [QMachine.runState, QMachine.runState]
  exact congrArg (fun Y => PMF.map Prod.fst (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (ProbOracleComp.sample H.init >>= Y) (zeroExtend ρ (Wires.card O))))
    (funext fun s => runFrom_adapt H f Y s)

end Adapt

/-! ### The two adapters -/

section Two

variable {O : Type}

/-- **The packet hash of a machine with stream 1's ports**: reads as `BitVec`s, and the extracted
address passed through. -/
abbrev hashOf (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) AddressReply) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P) :=
  adapt H fullReply

/-- **The packet hash of a blind machine** (stream 1's `forget`): reads as `BitVec`s, and
`extract` replying `none`. -/
abbrev hashOfBlind (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) HiddenPort.Reply) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P) :=
  adapt H blindReply

variable {WZ α : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- `run_adapt` for `hashOf`. -/
theorem run_hashOf (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) AddressReply)
    (Y : ProbOracleComp (HashPorts P WZ) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (hashOf H).run Y ρ = H.run (liftHash fullReply Y) ρ :=
  run_adapt H fullReply Y ρ

/-- `runState_adapt` for `hashOf`. -/
theorem runState_hashOf (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) AddressReply)
    (Y : ProbOracleComp (HashPorts P WZ) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (hashOf H).runState Y ρ = H.runState (liftHash fullReply Y) ρ :=
  runState_adapt H fullReply Y ρ

/-- `run_adapt` for `hashOfBlind`. -/
theorem run_hashOfBlind (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) HiddenPort.Reply)
    (Y : ProbOracleComp (HashPorts P WZ) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (hashOfBlind H).run Y ρ = H.run (liftHash blindReply Y) ρ :=
  run_adapt H blindReply Y ρ

/-- `runState_adapt` for `hashOfBlind`. -/
theorem runState_hashOfBlind (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) HiddenPort.Reply)
    (Y : ProbOracleComp (HashPorts P WZ) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (hashOfBlind H).runState Y ρ = H.runState (liftHash blindReply Y) ρ :=
  runState_adapt H blindReply Y ρ

end Two

/-! ### Budgets -/

/-- **The budget of the packet-hash interface**: `1` for a query or a read, `0` for `extract`. -/
def hashCost : HashQ P → ℕ
  | .query => 1
  | .read _ => 1
  | .extract _ => 0

/-- **The read budget**: `1` for a read, `0` otherwise. -/
def hashReadCost : HashQ P → ℕ
  | .query => 0
  | .read _ => 1
  | .extract _ => 0

theorem cost_toPort (q : HashQ P) : (toPort q).queryReadCost = hashCost q := by
  cases q <;> rfl

theorem readCost_toPort (q : HashQ P) : (toPort q).readCost = hashReadCost q := by
  cases q <;> rfl

section Budget

variable {Rp : HiddenPort P.Packet P.wb → Type} (f : (q : HashQ P) → Rp (toPort q) → HashSpec P q)
  {W α : Type}

/-- **The translation keeps budgets**: a program whose packet-hash calls cost at most `k` under
`cost` costs at most `k` under every `cost'` with `cost' (toPort q) ≤ cost q`. -/
theorem isCostBounded_liftHash {cost : HashQ P → ℕ} {cost' : HiddenPort P.Packet P.wb → ℕ}
    (hc : ∀ q, cost' (toPort q) ≤ cost q) {Y : ProbOracleComp (HashPorts P W) α} {k : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (WZ := W) (LE := HashLend P) cost) Y k) :
    OracleComp.IsCostBounded
      (portCost (WZ := W) (LE := HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb)
        cost') (liftHash f Y) k := by
  induction hY with
  | pure a k => exact .pure a k
  | liftBind qq cont k _ ih =>
    rcases qq with j | (op | ⟨q, e⟩)
    · exact .liftBind (Sum.inl j) _ k ih
    · exact .liftBind (Sum.inr (Sum.inl op)) _ k ih
    · cases q with
      | query =>
        exact (OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr ⟨.ro (.query fun _ => false), e⟩)) _ k
          fun y => ih (f .query y)).mono (Nat.add_le_add_left (hc .query) k)
      | read p =>
        exact (OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr ⟨.ro (.read p), e⟩)) _ k
          fun y => ih (f (.read p) y)).mono (Nat.add_le_add_left (hc (.read p)) k)
      | extract t =>
        exact (OracleComp.IsCostBounded.liftBind
          (Sum.inr (Sum.inr ⟨.extract (bitVecEquiv P.wb t), e⟩)) _ k
          fun y => ih (f (.extract t) y)).mono (Nat.add_le_add_left (hc (.extract t)) k)

/-- **The query budget carries over**: `portCost hashCost ↦ portCost HiddenPort.queryReadCost`. -/
theorem isCostBounded_liftHash_cost {Y : ProbOracleComp (HashPorts P W) α} {k : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (WZ := W) (LE := HashLend P) hashCost) Y k) :
    OracleComp.IsCostBounded
      (portCost (WZ := W) (LE := HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb)
        HiddenPort.queryReadCost) (liftHash f Y) k :=
  isCostBounded_liftHash f (fun q => (cost_toPort q).le) hY

/-- **The read budget carries over**: `portCost hashReadCost ↦ portCost HiddenPort.readCost`. -/
theorem isCostBounded_liftHash_readCost {Y : ProbOracleComp (HashPorts P W) α} {k : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (WZ := W) (LE := HashLend P) hashReadCost) Y k) :
    OracleComp.IsCostBounded
      (portCost (WZ := W) (LE := HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb)
        HiddenPort.readCost) (liftHash f Y) k :=
  isCostBounded_liftHash f (fun q => (readCost_toPort q).le) hY

end Budget

/-! ### The instance -/

variable (P)

/-- **The order on packets** that the cslib oracles need: the order of `Fin` along
`Fintype.equivFin`. It only decides which address `extract` returns among several hits. -/
noncomputable abbrev packetOrder : LinearOrder P.Packet :=
  LinearOrder.lift' (Fintype.equivFin P.Packet) (Fintype.equivFin P.Packet).injective

attribute [local instance] packetOrder

/-- **The extractable oracle of the packet hash**: `ExtractableOracle` at `n = P.wb`,
`addr = decode P.Packet`, with the order `packetOrder`. -/
noncomputable abbrev extractableHash :
    QMachine (ExtractWires P.Packet P.wb) (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) AddressReply :=
  ExtractableOracle P.wb (decode P.Packet)

/-- **The table oracle of the packet hash**: `TableOracle` at `n = P.wb`, `addr = decode P.Packet`,
with the order `packetOrder`. -/
noncomputable abbrev tableHash :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := P.Packet) (bits P.Packet) P.wb) AddressReply :=
  TableOracle P.wb (decode P.Packet)

end QromOT.BatchOTq.Sender.Bridge
