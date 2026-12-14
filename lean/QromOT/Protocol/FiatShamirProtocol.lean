module

public import QromOT.Protocol.FiatShamir
public import QromOT.Protocol.Interactive.Machine

/-! # Four-round batch OT in the session-local QROM

A caller can delay either input, inspect pending packets, inject packets on corrupted
ports, and query all four independent tables coherently. The tables are sampled in
full, as in the reference real experiment. This definition specifies their distribution;
it does not price full-table sampling as an efficient implementation.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.FS

open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable (P : Params)

inductive Message
  | keys (K : P.Flight1)
  | response (L : P.Flight4)
  | correction (u : P.Flight5)
  | payload (Y : P.Flight6)

inductive Query
  | deliver (i : Fin 2)
  | read (i : Fin 2)
  | inject (i : Fin 2) (m : Message P)
  | main | bind | first | challenge

abbrev Digests := BitVec P.wb × BitVec P.wb

abbrev lend : Query P → Type
  | .main => Fin (bits P.Addr + P.w)
  | .bind => Fin (bits P.Packet + P.wb)
  | .first => Fin (bits P.Flight1 + P.wb)
  | .challenge => Fin (bits (Digests P) + bits P.Seed)
  | _ => Empty

inductive ReceiverPhase
  | start
  | checking (firstDigest : BitVec P.wb)
  | waiting (labels : P.Row → P.L)
  | done (result : OTOutput P.Output)

structure State where
  T : P.Table
  bind : P.BindTable
  H : Hashes P
  r : RecvCoins P
  s : SendCoins P
  choice : Option P.Choice := none
  pairs : Option P.Pairs := none
  receiver : ReceiverPhase P := .start
  sender : Option (P.Flight4 × P.L) := none
  sentPayload : Bool := false
  fromSender : Option (Message P) := none
  fromReceiver : Option (Message P) := none

variable {P}
abbrev Step (P : Params) := Option (Message P) × State P

def senderStep (st : State P) : Step P :=
  match st.fromReceiver, st.sender, st.sentPayload with
  | some (.keys K), none, false =>
    let reply := respond st.T st.H st.bind st.s K
    let out := some (.response reply.1)
    (out, { st with sender := some reply, fromSender := out })
  | some (.correction u), some reply, false =>
    match st.pairs with
    | some msgs =>
      let out := (Sender.flight6 st.T st.s msgs (some reply) (some u)).map Message.payload
      (out, { st with sentPayload := true, fromSender := out })
    | none => (none, st)
  | _, _, _ => (none, st)

def receiverStep (startAllowed : Bool) (st : State P) : Step P :=
  match st.receiver, st.fromSender with
  | .start, _ =>
    if startAllowed then
      let K := Receiver.flight1 st.T st.r
      let out := some (.keys K)
      (out, { st with receiver := .checking (st.H.first K), fromReceiver := out })
    else (none, st)
  | .checking d, some (.response reply) =>
    match st.choice with
    | none => (none, st)
    | some σ =>
      match check st.T st.H st.bind st.r d reply with
      | none => (none, { st with receiver := .done .aborted })
      | some lab =>
        let out := (Receiver.flight5 st.r σ (some lab)).map Message.correction
        (out, { st with receiver := .waiting lab, fromReceiver := out })
  | .waiting lab, some (.payload Y) =>
    match st.choice.bind (fun σ => Receiver.output st.T st.r σ (some lab) (some Y)) with
    | some o => (none, { st with receiver := .done (.delivered o) })
    | none => (none, st)
  | _, _ => (none, st)

def party (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (st : State P) :
    Option (OTOutput P.Output) × State P :=
  if i ∈ C then (none, st) else
  match x with
  | .send m => if i = 0 ∧ st.pairs.isNone then (none, { st with pairs := some m }) else (none, st)
  | .choose σ => if i = 1 ∧ st.choice.isNone then (none, { st with choice := some σ }) else (none, st)
  | .query => match i, st.receiver with
    | 1, .done o => (some o, st)
    | _, _ => (none, st)

def onBits {α : Type} [PortCode α] {n : ℕ} (f : α → Fin n → Bool)
    (x : Fin (bits α) → Bool) : Fin n → Bool :=
  match decode α x with
  | some a => f a
  | none => fun _ => false

def gate {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (st : State P) :
    ProbOracleComp (QPorts (Empty ⊕ Fin (n + m)) (fun _ : Empty => Empty) OracleSpec.empty) (Step P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m, Function.Embedding.inr, .unitary (xorGate f)⟩)
  return (none, st)

def network (C : Finset (Fin 2)) (q : Query P) (st : State P) :
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (fun _ : Empty => Empty) OracleSpec.empty) (Step P) :=
  match q with
  | .deliver i => pure (if i ∈ C then (none, st) else if i = 0 then senderStep st else receiverStep true st)
  | .read i => pure (if i = 0 then st.fromSender else st.fromReceiver, st)
  | .inject i m =>
    if i ∉ C then pure (none, st) else
    if i = 0 then
      let st' := { st with fromSender := some m }
      pure (if 1 ∈ C then (none, st') else receiverStep false st')
    else
      let st' := { st with fromReceiver := some m }
      pure (if 0 ∈ C then (none, st') else senderStep st')
  | .main => gate (mainFun P st.T) st
  | .bind => gate (bindFun P st.bind) st
  | .first => gate (onBits (fun K => bitVecEquiv P.wb (st.H.first K))) st
  | .challenge => gate (onBits (fun a : Digests P => code P.Seed (st.H.challenge a))) st

variable (P) [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Native CSLib real protocol with four wire messages and four coherent query domains. -/
def protocol (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QProtocol 2 (BatchInput P) (OTOutput P.Output) (Query P) (Option (Message P))
      (fun _ => Empty) (fun _ => LP P) (fun _ => lend P) :=
  fun _ C => {
    State := State P
    init := do
      let (T, hb) ← RO.init P
      let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
      let challenge ← ProbComp.uniform (Digests P → P.Seed)
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      return { T, bind := hb, H := ⟨first, challenge⟩, r, s }
    handle := fun
      | .inl (i, x) => fun st => pure (party C i x st)
      | .inr q => network C q }

end QromOT.BatchOT.FS
