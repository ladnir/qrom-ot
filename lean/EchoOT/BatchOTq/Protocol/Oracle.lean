module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

public import EchoOT.BatchOTq.Oracle.Layout
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# The plain random oracle `ro`

The random oracle of the batch oblivious transfer as a cslib functionality: a `QMachine` with no
register (`QFunctionality`) whose classical state is the main table and the packet hash,
`(T : P.Table, Hb : P.BindTable)`, both uniform at `init`. Its ports (`RO.Port`):

* `mainQuery` lends `bits P.Addr + P.w` wires and applies the XOR gate of `mainFun P T` to them:
  the coherent main-table query;
* `bindQuery` lends `bits P.Packet + P.wb` wires and applies the XOR gate of `bindFun P Hb`: the
  coherent packet-hash query;
* `mainRead a` and `bindRead p` lend nothing and read `T a` and `Hb p`: the honest parties'
  classical reads.

It has no `refresh` and no `bindWrite`: it is the plain oracle of the real execution, not
`roRefresh` of the `StepSalt` pilot. The uniform draw of `T` needs `[Nonempty P.Table]`, the only
instance hypothesis; `P.BindTable` is nonempty since `BitVec P.wb` is.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The ports of the plain random oracle. -/
inductive RO.Port : Type
  /-- The coherent main-table query. -/
  | mainQuery
  /-- The coherent packet-hash query. -/
  | bindQuery
  /-- A classical read of the main table at `a`. -/
  | mainRead (a : P.Addr)
  /-- A classical read of the packet hash at `p`. -/
  | bindRead (p : P.Packet)

/-- The wires each port lends: the query and response wires of the coherent ports, none for the
reads. -/
abbrev RO.lend : RO.Port P → Type
  | .mainQuery => Fin (bits P.Addr + P.w)
  | .bindQuery => Fin (bits P.Packet + P.wb)
  | .mainRead _ => Empty
  | .bindRead _ => Empty

/-- The classical reply of each port. -/
abbrev RO.reply : RO.Port P → Type
  | .mainQuery => Unit
  | .bindQuery => Unit
  | .mainRead a => P.Val a
  | .bindRead _ => BitVec P.wb

/-- The oracle's state: the main table and the packet hash. -/
abbrev RO.State : Type := P.Table × P.BindTable

/-- The oracle's initial law: `T` and `Hb` uniform and independent. -/
noncomputable def RO.init [Nonempty P.Table] : ProbComp (RO.State P) := do
  let T ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  return (T, Hb)

/-- The coherent main-table query on the wires `w`: the XOR gate of `mainFun P T`. -/
noncomputable abbrev mainGateOp {V : Type} (T : P.Table) (w : Fin (bits P.Addr + P.w) ↪ V) :
    QOp V :=
  ⟨bits P.Addr + P.w, w, .unitary (xorGate (mainFun P T))⟩

/-- The coherent packet-hash query on the wires `w`: the XOR gate of `bindFun P Hb`. -/
noncomputable abbrev bindGateOp {V : Type} (Hb : P.BindTable)
    (w : Fin (bits P.Packet + P.wb) ↪ V) : QOp V :=
  ⟨bits P.Packet + P.wb, w, .unitary (xorGate (bindFun P Hb))⟩

/-- **The plain random oracle.** -/
noncomputable def ro [Nonempty P.Table] :
    QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (RO.lend P) (RO.reply P) where
  State := RO.State P
  init := RO.init P
  handle
    | .mainQuery => fun s => do
        let _ ← ProbOracleComp.query
          (spec := QPorts (Empty ⊕ Fin (bits P.Addr + P.w)) (fun _ : Empty => Empty)
            OracleSpec.empty) (.inl (mainGateOp P s.1 Function.Embedding.inr))
        return ((), s)
    | .bindQuery => fun s => do
        let _ ← ProbOracleComp.query
          (spec := QPorts (Empty ⊕ Fin (bits P.Packet + P.wb)) (fun _ : Empty => Empty)
            OracleSpec.empty) (.inl (bindGateOp P s.2 Function.Embedding.inr))
        return ((), s)
    | .mainRead a => fun s => pure (s.1 a, s)
    | .bindRead p => fun s => pure (s.2 p, s)

end EchoOT.BatchOTq
