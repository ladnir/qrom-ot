module

public import QromOT.Protocol.Interactive.Oracle

/-!
# The packet-hash interface of the corrupt-sender hybrids

The hybrids of the corrupt-sender case are `(SOuter cfg).comp H`, where `H` is a machine exporting
the packet-hash interface fixed here (plan D7):

* `query`: the coherent packet-hash query, lending `bits P.Packet + P.wb` wires (as `ro`'s
  `bindQuery`); reply `Unit`;
* `read p`: a classical read of the packet hash at `p`; reply `BitVec P.wb`;
* `extract t`: the extraction at the digest `t`; reply `Option P.Packet`, the measured `ê`.

`hashTable P` is the plain table: state `P.BindTable`, uniform at `init`, `query` applies
`bindGateOp` (the gate of `ro`'s `bindQuery`), `read p` returns the table value, `extract` returns
`none` and changes nothing. Stream 1's `forget TableOracle` and `forget ExtractableOracle` export
the same interface.

## Main definitions

* `HashQ`, `HashLend`, `HashSpec`, `HashPorts`: the interface.
* `callQuery`, `callRead`, `callExtract`: the three calls, as programs of a client.
* `hashTable`.

## Main results

* `hashTable_runFrom_read`, `hashTable_runFrom_extract`, `hashTable_runFrom_query`: the calls,
  answered by `hashTable P` placed below a caller (`QMachine.below`).
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The ports of the packet-hash interface. -/
inductive HashQ : Type
  /-- The coherent packet-hash query. -/
  | query
  /-- A classical read of the packet hash at `p`. -/
  | read (p : P.Packet)
  /-- The extraction at the digest `t`. -/
  | extract (t : BitVec P.wb)

/-- The wires each port lends: the query and response wires of `query`, none otherwise. -/
abbrev HashLend : HashQ P → Type
  | .query => Fin (bits P.Packet + P.wb)
  | .read _ => Empty
  | .extract _ => Empty

/-- The classical reply of each port. -/
abbrev HashSpec : HashQ P → Type
  | .query => Unit
  | .read _ => BitVec P.wb
  | .extract _ => Option P.Packet

/-- The ports of a client of the packet-hash interface, with wires `V`. -/
abbrev HashPorts (V : Type) := QPorts V (HashLend P) (HashSpec P)

variable {P}

/-- The coherent packet-hash query on the wires `w`. -/
def callQuery {V : Type} (w : Fin (bits P.Packet + P.wb) ↪ V) :
    ProbOracleComp (HashPorts P V) Unit :=
  ProbOracleComp.query (spec := HashPorts P V) (.inr ⟨.query, w⟩)

/-- A classical read of the packet hash at `p`. -/
def callRead {V : Type} (p : P.Packet) : ProbOracleComp (HashPorts P V) (BitVec P.wb) :=
  ProbOracleComp.query (spec := HashPorts P V)
    (.inr ⟨.read p, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

/-- The extraction at the digest `t`. -/
def callExtract {V : Type} (t : BitVec P.wb) : ProbOracleComp (HashPorts P V) (Option P.Packet) :=
  ProbOracleComp.query (spec := HashPorts P V)
    (.inr ⟨.extract t, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

variable (P)

/-- **The plain packet hash**: a uniform table, the coherent gate of `bindFun`, classical reads,
and an extraction that measures nothing and replies `none`. -/
noncomputable def hashTable :
    QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P) where
  State := P.BindTable
  init := ProbComp.uniform P.BindTable
  handle
    | .query => fun Hb => do
        let _ ← ProbOracleComp.query
          (spec := QPorts (Empty ⊕ Fin (bits P.Packet + P.wb)) (fun _ : Empty => Empty)
            OracleSpec.empty) (.inl (bindGateOp P Hb Function.Embedding.inr))
        return ((), Hb)
    | .read p => fun Hb => pure (Hb p, Hb)
    | .extract _ => fun Hb => pure (none, Hb)

/-! ### The calls, answered by `hashTable` -/

section Below

variable {P} {OA L V : Type} (ρ : (OA ⊕ Empty) ⊕ L ↪ V) (Hb : P.BindTable)

/-- A read is answered from the table. -/
theorem hashTable_runFrom_read (p : P.Packet) :
    ((hashTable P).below OA ρ).runFrom (callRead p) Hb = pure (Hb p, Hb) :=
  Machine.runFrom_query _ _ _

/-- The extraction replies `none`. -/
theorem hashTable_runFrom_extract (t : BitVec P.wb) :
    ((hashTable P).below OA ρ).runFrom (callExtract t) Hb = pure (none, Hb) :=
  Machine.runFrom_query _ _ _

/-- The coherent query applies the gate of `bindFun P Hb` on the lent wires, placed by
`innerWires ρ`. -/
theorem hashTable_runFrom_query (w : Fin (bits P.Packet + P.wb) ↪ OA ⊕ L) :
    ((hashTable P).below OA ρ).runFrom (callQuery w) Hb =
      (fun _ => ((), Hb)) <$> ProbOracleComp.query
        (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (bindGateOp P Hb (Function.Embedding.inr.trans (innerWires ρ w)))) := by
  refine (Machine.runFrom_query _ _ _).trans ?_
  refine (QMachine.below_handle_inr _ _ _ _ _ _).trans ?_
  simp only [hashTable, StateT.run, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    wireMap_inl, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  rfl

end Below

end QromOT.BatchOTq.Sender
