module

public import QromOT.Security.OracleSimulation.ReceiverReads
public import QromOT.Security.OracleSimulation.Parallel
public import QromOT.Security.OracleSimulation.PassivePorts

/-! # A corrupt-receiver controller over two routed oracle backends -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Receiver.Glue
  QromOT.BatchOTq.Receiver.Sim QromOT.BatchOTq.Compact
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} {V : Type}

/-- The controller stores the unique programmed packet alongside the audited transcript and
private row/output coins. It samples the opposite tags only at the transition producing flight four. -/
structure Memory (P : Params) where
  r : P.Row → P.L
  η : P.Salt
  ξ : RCoin P
  ζ : P.OutSalt
  h : BitVec P.wb
  oM : Fin P.n → P.M
  phase : Receiver.Sim.SPhase P
  out : NetR P
  rOut : NetR P
  programmed : Option P.Packet

abbrev Lend (P : Params) := Sum.elim (FLend P) (RoutedLend P)
abbrev Reply (P : Params) := FSpec P ⊕ₒ RoutedReply P
abbrev Ports (P : Params) (V : Type) := QPorts V (Lend P) (Reply P)

/-- Issue a call on the ideal functionality's routed network interface. -/
def ideal (q : FQ P) : ProbOracleComp (Ports P V) (FRep P) :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inl q, noWires q⟩)

/-- Place a classical read program on the two imported typed backends. -/
def oracle : (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) →
    ProbOracleComp (Ports P V) (ROPorts P V q)
  | .inl op => ProbOracleComp.query (spec := Ports P V) (.inl op)
  | .inr ⟨.mainRead a, l⟩ =>
    ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inl (.read a)), l⟩)
  | .inr ⟨.bindRead pkt, l⟩ =>
    ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inr (.read pkt)), l⟩)
  | .inr ⟨.mainQuery, l⟩ =>
    ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inl (.query fun _ => false)), l⟩)
  | .inr ⟨.bindQuery, l⟩ =>
    ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inr (.query fun _ => false)), l⟩)

variable [Nonempty P.Table] [Nonempty P.Offset]

/-- The actual sender-side message handling, with table reads requested only on the branch
that needs them. The opposite tags are independent of the incoming third flight. -/
noncomputable def send (encS : ProbComp P.EncCoins) (s : Memory P) (m : Flight P) :
    ProbOracleComp (Ports P V) (NetR P × Memory P) :=
  match s.phase, m with
  | .wait1, .f1 f1 => pure (some (.f2 s.h), {s with phase := .wait3 f1, out := some (.f2 s.h)})
  | .wait3 f1, .f3 ρ => do
    let o ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
    let f4 ← ProbOracleComp.simulate oracle (readReceiverF4 encS s.r s.η s.ξ f1 ρ o)
    return (some (.f4 f4), {s with phase := .wait5, out := some (.f4 f4), programmed := some f4.1})
  | .wait5, .f5 f5 => do
    let st ← ideal (.inr .query)
    if ready st then
      let _ ← ideal (.inl (1, .choose (chosen s.r f5)))
      let _ ← ideal (.inr .deliver)
      let o ← ideal (.inl (1, .query))
      match o with
      | .inl (some (.delivered v)) =>
        let f6 ← ProbOracleComp.simulate oracle (readReceiverF6 s.r s.ζ f5 s.oM v)
        return (some (.f6 f6), {s with phase := .done f5, out := some (.f6 f6)})
      | _ => return (none, s)
    else return (none, s)
  | _, _ => pure (none, s)

/-- Each coherent binding query excludes the programmed packet, then XORs its digest.
Before programming, the full query is forwarded. -/
noncomputable def net (encS : ProbComp P.EncCoins) : (q : NetQ P) → Memory P →
    ProbOracleComp (Ports P (Empty ⊕ LN P q)) (RoutedNetR (OTOutput P.Output) (NetR P) × Memory P)
  | .deliver i, s =>
    if i = 0 then match s.rOut with
      | some m => Prod.map .inr id <$> send encS s m
      | none => pure (.inr none, s)
    else pure (.inr none, s)
  | .read i, s => pure (.inr (if i = 0 then s.out else s.rOut), s)
  | .inject i m, s =>
    if i = 0 then pure (.inr none, s)
    else Prod.map .inr id <$> send encS {s with rOut := some m} m
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query (spec := Ports P _)
      (.inr ⟨.inr (.inl (.query fun _ => false)), Function.Embedding.inr⟩)
    return (.inr none, s)
  | .ro .bindQuery, s => do
    match s.programmed with
    | none =>
      let _ ← ProbOracleComp.query (spec := Ports P _)
        (.inr ⟨.inr (.inr (.query fun _ => false)), Function.Embedding.inr⟩)
      return (.inr none, s)
    | some pkt =>
      let write := receiverBindWrite pkt s.h
      let _ ← ProbOracleComp.query (spec := Ports P _)
        (.inr ⟨.inr (.inr (.query fun p => (write p).isSome)), Function.Embedding.inr⟩)
      let _ ← ProbOracleComp.query (spec := Ports P _) (.inl ⟨_, Function.Embedding.inr,
        .unitary (xorGate (writeAnswer (bindEnc P) (decode P.Packet) write))⟩)
      return (.inr none, s)

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The open receiver simulator forwards the ideal calls and imports the two routed oracles. -/
noncomputable def controller (encS : ProbComp P.EncCoins) :
    QMachine Empty (Lend P) (Reply P) (Sum.elim (LP P) (LN P))
      (netSpec (RoutedNetQ 2 (BatchInput P) (NetQ P)) (RoutedNetR (OTOutput P.Output) (NetR P))) where
  State := Memory P
  init := do
    let r ← ProbComp.uniform (P.Row → P.L)
    let η ← ProbComp.uniform P.Salt
    let ξ ← (rowsPart P encS).coinS
    let h ← ProbComp.uniform (BitVec P.wb)
    let oM ← ProbComp.uniform (Fin P.n → P.M)
    let ζ ← ProbComp.uniform P.OutSalt
    return ⟨r, η, ξ, ζ, h, oM, .wait1, none, none, none⟩
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr q => net encS q

/-- The simulator instantiated with either two uniform tables or two compressed oracle machines. -/
noncomputable def withBackends {OA OB : Type} (encS : ProbComp P.EncCoins)
    (A : MainOracle P OA) (B : BindOracle P OB) : Simulator P (Empty ⊕ (OA ⊕ OB)) :=
  (controller encS).comp (Parallel.keepRight (Parallel.pair A B) (FLend P) (FSpec P))

/-- The table-backed receiver simulator. -/
noncomputable abbrev simRt (encS : ProbComp P.EncCoins) :=
  withBackends encS (tableMain P) (tableBind P)

/-- The receiver simulator with independent compressed main and binding oracles. -/
noncomputable abbrev simRc (encS : ProbComp P.EncCoins) :=
  withBackends encS (compressedMain P) (compressedBind P)

end QromOT.BatchOTq.Compact.ReceiverCore
