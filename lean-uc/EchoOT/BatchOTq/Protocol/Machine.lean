module

public import EchoOT.BatchOTq.Protocol.Ideal
public import EchoOT.BatchOTq.Protocol.Reads
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import EchoOT.BatchOTq.Common.Basic
public import EchoOT.BatchOTq.Common.PMF
public import EchoOT.BatchOTq.Common.Comp

/-!
# The protocol `π` and `batchOT`

`π P encS keyS κ C` is one classical machine (register `Empty`) holding both honest parties of the
six-flight batch oblivious transfer. It imports the ports of the plain random oracle `ro`, and
`batchOT P encS keyS := fun κ C => (π P encS keyS κ C).comp (ro P)` is a `QProtocol`.

## Interface

* Party port, lending nothing (`LP`): `(0, send msgs)`, `(1, choose σ)`, `(1, query)`, the
  inputs of `fbatchOT`.
* Network port (`NetQ`), replies `NetR = Option (Flight P)`:
  * `deliver i`, `read i`, `inject i m`, lending nothing;
  * `ro q` for `q = mainQuery, bindQuery`, lending the oracle's query and response wires
    (`LN P (.ro q) = RO.lend P q.toPort`), forwarded to the oracle's port `q`.
* The honest parties are classical and every flight is a classical value. Their reads of the
  oracle are internal calls of `mainRead`/`bindRead` (`Protocol/Reads.lean`), not network ports.

## Semantics

Each party keeps its phase (the flight it expects next) and its last outgoing flight `out`.

* **Stalls.** A party acts only on the flight it expects next, and only once it has what that
  flight needs; otherwise the call is ignored, with no state change and reply `none`. The adversary
  may deliver again later.
* **Flight 1.** The receiver produces flight 1 on its first `deliver 1` (the adversary schedules
  it); its choice `σ` is not needed until flight 5. Only the first flight 1 is accepted by the
  sender: afterwards it no longer expects flight 1.
* **Inputs needed.** The receiver needs `σ` to answer flight 4 with flight 5. The sender needs
  `msgs` to answer flight 5 with flight 6.
* `deliver i`, for `i ∉ C`: party `i` processes the other party's last outgoing flight; the reply is
  party `i`'s new outgoing flight, or `none`. For `i ∈ C` it is ignored.
* `read i`: party `i`'s last outgoing flight.
* `inject i m`, for `i ∈ C`: `m` becomes party `i`'s last outgoing flight, and the other party, if
  honest, processes it at once; the reply is that party's new outgoing flight, or `none`. For
  `i ∉ C` it is ignored.
* `ro q`: the oracle's coherent port `q`, on the lent wires; the reply is `none`.
* Party port: `(0, send msgs)` and `(1, choose σ)` are write-once; `(1, query)` returns
  `delivered out` after flight 6 and `aborted` after failed flight-4 checks, else `none`. Every
  other input is ignored. For `i ∈ C`, `π` ignores party-port calls of party `i` (no state change):
  `routeCorrupt` routes the adversary's inputs for a corrupted party there.
* An aborted receiver sends nothing more; its `out` keeps its last flight.

## Coins

The coins are drawn at `init`. `P.encLaw` and `P.keyLaw` are arbitrary `PMF`s, while `ProbComp`
samples uniform `Fin`s only, so `π` takes samplers `encS : ProbComp P.EncCoins` and
`keyS : ProbComp P.KeyCoins` for one row; the coins of all rows are independent draws
(`samplePi`). The hypotheses `encS.eval = P.encLaw` and `keyS.eval = P.keyLaw` are needed only by
later proofs. The uniform coins need the instances `[Nonempty P.Seed] [Nonempty P.OutSeed]`
(receiver) and `[Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
[Nonempty P.OutSalt]` (sender); `ro` needs `[Nonempty P.Table]`.

## Main definitions

* `Flight`, `CohQ`, `NetQ`, `NetR`, `LP`, `LN`.
* `SState`, `RState`, `PState`: the parties' states.
* `senderOn`, `receiverOn`, `receiverStart`: the honest steps with the tables in hand; `senderOnQ`,
  `receiverOnQ`, `receiverStartQ`: the same steps reading the oracle.
* `π`, `batchOT`.

## Main results

* `runFrom_senderOnQ`: against a machine that answers the reads from `T` and `Hb`, the sender's
  reading step is `senderOn T Hb`.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-! ### Flights and the network port -/

/-- A flight, tagged by its number. -/
inductive Flight : Type
  | f1 (m : P.Flight1)
  | f2 (m : P.Flight2)
  | f3 (m : P.Flight3)
  | f4 (m : P.Flight4)
  | f5 (m : P.Flight5)
  | f6 (m : P.Flight6)

/-- The coherent oracle ports that the network port exposes. -/
inductive CohQ : Type
  | mainQuery
  | bindQuery

/-- The oracle port of a coherent network query. -/
abbrev CohQ.toPort : CohQ → RO.Port P
  | .mainQuery => .mainQuery
  | .bindQuery => .bindQuery

/-- The network port of `π`. -/
inductive NetQ : Type
  /-- Party `i` processes the other party's last outgoing flight. -/
  | deliver (i : Fin 2)
  /-- Party `i`'s last outgoing flight. -/
  | read (i : Fin 2)
  /-- The flight `m` of the corrupted party `i`. -/
  | inject (i : Fin 2) (m : Flight P)
  /-- A coherent oracle query, on the lent wires. -/
  | ro (q : CohQ)

/-- The network replies: a flight, or `none`. -/
abbrev NetR : Type := Option (Flight P)

/-- The party port lends nothing. -/
abbrev LP : Fin 2 × BatchInput P → Type := fun _ => Empty

/-- The network port lends the oracle's wires on `ro q`, and nothing otherwise. -/
abbrev LN : NetQ P → Type
  | .ro q => RO.lend P (q.toPort P)
  | _ => Empty

/-! ### Coins -/

/-- `k` independent draws of `S`. -/
noncomputable def sampleVec {α : Type} (S : ProbComp α) : (k : ℕ) → ProbComp (Fin k → α)
  | 0 => pure (Fin.elim0 : Fin 0 → α)
  | k + 1 => do
      let a ← S
      let v ← sampleVec S k
      return Fin.cons a v

/-- Independent draws of `S`, one for each element of a finite type. -/
noncomputable def samplePi {ι α : Type} [Fintype ι] (S : ProbComp α) : ProbComp (ι → α) :=
  (fun v => v ∘ Fintype.equivFin ι) <$> sampleVec S (Fintype.card ι)

/-- A lazy coin: the stored value, or a uniform draw. -/
noncomputable def drawOpt {α : Type} [Fintype α] [Nonempty α] : Option α → ProbComp α
  | some a => pure a
  | none => ProbComp.uniform α

/-- The receiver's coins, drawn as `RecvCoins.average` averages: uniform, except the key coins of
each row, drawn by `keyS`. -/
noncomputable def recvCoinsS [Nonempty P.Seed] [Nonempty P.OutSeed]
    (keyS : ProbComp P.KeyCoins) : ProbComp (RecvCoins P) := do
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let key ← samplePi keyS
  let z ← ProbComp.uniform (P.Row → P.Pad)
  let d ← ProbComp.uniform (P.Row → P.Pad)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  return ⟨b, key, z, d, ρ, ab⟩

/-- The sender's coins, drawn as `SendCoins.average` averages: uniform, except the encryption coins
of each row, drawn by `encS`. -/
noncomputable def sendCoinsS [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
    [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins) :
    ProbComp (SendCoins P) := do
  let r ← ProbComp.uniform (P.Row → P.L)
  let Δ₀ ← ProbComp.uniform {Δ : P.L // P.π Δ = 1}
  let η ← ProbComp.uniform P.Salt
  let D₀ ← ProbComp.uniform P.Offset
  let D₁ ← ProbComp.uniform P.Offset
  let enc ← samplePi encS
  let ζ ← ProbComp.uniform P.OutSalt
  return ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩

/-! ### The parties' states -/

/-- The sender's phase: the flight it expects next. -/
inductive SPhase : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Sent flight 2 for the packet `L`; expects flight 3. -/
  | wait3 (L : P.Packet)
  /-- Sent flight 4, with `Δ`; expects flight 5. -/
  | wait5 (st : P.Flight4 × P.L)
  /-- Sent flight 6. -/
  | done

/-- The sender's state. -/
structure SState : Type where
  /-- Its coins. -/
  coins : SendCoins P
  /-- Its input, write-once. -/
  msgs : Option P.Pairs
  /-- The flight it expects next. -/
  phase : SPhase P
  /-- Its last outgoing flight. -/
  out : Option (Flight P)

/-- The receiver's phase. -/
inductive RPhase : Type
  /-- Has not sent flight 1. -/
  | start
  /-- Sent flight 1; expects flight 2. -/
  | wait2
  /-- Sent flight 3 after the digest `h`; expects flight 4. -/
  | wait4 (h : P.Flight2)
  /-- Sent flight 5 with the labels `lab`; expects flight 6. -/
  | wait6 (lab : P.Row → P.L)
  /-- Received flight 6; its output. -/
  | done (o : P.Output)
  /-- Its flight-4 checks failed. -/
  | aborted

/-- The receiver's state. -/
structure RState : Type where
  /-- Its coins. -/
  coins : RecvCoins P
  /-- Its input, write-once. -/
  σ : Option P.Choice
  /-- The flight it expects next. -/
  phase : RPhase P
  /-- Its last outgoing flight. -/
  out : Option (Flight P)

/-- The state of `π`: both parties. -/
structure PState : Type where
  rcv : RState P
  snd : SState P

variable {P}

/-- The sender's initial state. -/
def SState.init (c : SendCoins P) : SState P := ⟨c, none, .wait1, none⟩

/-- The receiver's initial state. -/
def RState.init (c : RecvCoins P) : RState P := ⟨c, none, .start, none⟩

/-- The receiver's output on `query`. -/
def RState.output (s : RState P) : Option (OTOutput P.Output) :=
  match s.phase with
  | .done o => some (.delivered o)
  | .aborted => some .aborted
  | _ => none

/-! ### The honest steps, with the tables in hand -/

/-- The sender's input `x`: `send msgs` is write-once; every other input is ignored. -/
def senderInput (x : BatchInput P) (s : SState P) : Option (OTOutput P.Output) × SState P :=
  match x, s.msgs with
  | .send msgs, none => (none, { s with msgs := some msgs })
  | _, _ => (none, s)

/-- The receiver's input `x`: `choose σ` is write-once, `query` returns the output. -/
def receiverInput (x : BatchInput P) (s : RState P) : Option (OTOutput P.Output) × RState P :=
  match x with
  | .choose σ => match s.σ with
    | none => (none, { s with σ := some σ })
    | some _ => (none, s)
  | .query => (s.output, s)
  | .send _ => (none, s)

/-- **The honest sender** processes the flight `m`, reading the tables `T` and `Hb`. The reply is
its new outgoing flight, or `none` when it ignores `m`. -/
def senderOn (T : P.Table) (Hb : P.BindTable) (s : SState P) (m : Flight P) :
    Option (Flight P) × SState P :=
  match s.phase, m with
  | .wait1, .f1 f1 =>
    let L := Sender.packet T s.coins f1
    (some (.f2 (Hb L)), { s with phase := .wait3 L, out := some (.f2 (Hb L)) })
  | .wait3 L, .f3 ρ =>
    let td := (Sender.tags T s.coins ρ, Sender.delta T s.coins ρ)
    let s' : SState P :=
      { s with phase := .wait5 ((L, td.1), td.2), out := some (.f4 (L, td.1)) }
    (some (.f4 (L, td.1)), s')
  | .wait5 st, .f5 f5 =>
    match s.msgs with
    | some msgs =>
      match Sender.flight6 T s.coins msgs (some st) (some f5) with
      | some f6 => (some (.f6 f6), { s with phase := .done, out := some (.f6 f6) })
      | none => (none, s)
    | none => (none, s)
  | _, _ => (none, s)

/-- The honest receiver's first flight, on its first `deliver 1`. -/
def receiverStart (T : P.Table) (s : RState P) : Option (Flight P) × RState P :=
  match s.phase with
  | .start =>
    let f1 := Receiver.flight1 T s.coins
    (some (.f1 f1), { s with phase := .wait2, out := some (.f1 f1) })
  | _ => (none, s)

/-- **The honest receiver** processes the flight `m`, reading the tables `T` and `Hb`. -/
def receiverOn (T : P.Table) (Hb : P.BindTable) (s : RState P) (m : Flight P) :
    Option (Flight P) × RState P :=
  match s.phase, m with
  | .wait2, .f2 h =>
    match Receiver.flight3 s.coins (some h) with
    | some ρ => (some (.f3 ρ), { s with phase := .wait4 h, out := some (.f3 ρ) })
    | none => (none, s)
  | .wait4 h, .f4 f4 =>
    match s.σ with
    | some σ =>
      match Receiver.onFlight4 T Hb s.coins (some h) (some f4) with
      | some lab =>
        match Receiver.flight5 s.coins σ (some lab) with
        | some f5 => (some (.f5 f5), { s with phase := .wait6 lab, out := some (.f5 f5) })
        | none => (none, s)
      | none => (none, { s with phase := .aborted })
    | none => (none, s)
  | .wait6 lab, .f6 f6 =>
    match s.σ with
    | some σ =>
      match Receiver.output T s.coins σ (some lab) (some f6) with
      | some o => (none, { s with phase := .done o })
      | none => (none, s)
    | none => (none, s)
  | _, _ => (none, s)

/-- A party input to `π`: ignored for a corrupted party; the sender's or the receiver's input
otherwise. -/
def partyStep (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (s : PState P) :
    Option (OTOutput P.Output) × PState P :=
  if i ∈ C then (none, s)
  else if i = 0 then
    let r := senderInput x s.snd
    (r.1, { s with snd := r.2 })
  else
    let r := receiverInput x s.rcv
    (r.1, { s with rcv := r.2 })

/-! ### The honest steps, reading the oracle -/

section Reading

variable [Nonempty P.Table] {V : Type}

/-- The table that a party's local copy holds where it has read nothing. -/
noncomputable def dfltTable : P.Table := Classical.arbitrary _

/-- `senderOn`, reading the oracle: each value that depends on the tables is read by
`readEval`/`readBind` on the addresses it depends on (`Protocol/Reads.lean`). -/
noncomputable def senderOnQ (s : SState P) (m : Flight P) :
    ProbOracleComp (ROPorts P V) (Option (Flight P) × SState P) :=
  match s.phase, m with
  | .wait1, .f1 f1 => do
    let L ← readEval dfltTable (packetReads f1) (packetReads₂ f1)
      (fun T => Sender.packet T s.coins f1)
    let h ← readBind L
    return (some (.f2 h), { s with phase := .wait3 L, out := some (.f2 h) })
  | .wait3 L, .f3 ρ => do
    let td ← readEval dfltTable (tagReads ρ) (tagReads₂ s.coins ρ)
      (fun T => (Sender.tags T s.coins ρ, Sender.delta T s.coins ρ))
    let s' : SState P :=
      { s with phase := .wait5 ((L, td.1), td.2), out := some (.f4 (L, td.1)) }
    return (some (.f4 (L, td.1)), s')
  | .wait5 st, .f5 f5 =>
    match s.msgs with
    | some msgs => do
      let r ← readEval dfltTable (flight6Reads s.coins st f5) (fun _ => ∅)
        (fun T => Sender.flight6 T s.coins msgs (some st) (some f5))
      match r with
      | some f6 => return (some (.f6 f6), { s with phase := .done, out := some (.f6 f6) })
      | none => return (none, s)
    | none => pure (none, s)
  | _, _ => pure (none, s)

/-- `receiverStart`, reading the oracle. -/
noncomputable def receiverStartQ (s : RState P) :
    ProbOracleComp (ROPorts P V) (Option (Flight P) × RState P) :=
  match s.phase with
  | .start => do
    let f1 ← readEval dfltTable (flight1Reads s.coins) (flight1Reads₂ s.coins)
      (fun T => Receiver.flight1 T s.coins)
    return (some (.f1 f1), { s with phase := .wait2, out := some (.f1 f1) })
  | _ => pure (none, s)

/-- `receiverOn`, reading the oracle. The digest check reads the packet hash at the packet only. -/
noncomputable def receiverOnQ (s : RState P) (m : Flight P) :
    ProbOracleComp (ROPorts P V) (Option (Flight P) × RState P) :=
  match s.phase, m with
  | .wait2, .f2 h =>
    match Receiver.flight3 s.coins (some h) with
    | some ρ => pure (some (.f3 ρ), { s with phase := .wait4 h, out := some (.f3 ρ) })
    | none => pure (none, s)
  | .wait4 h, .f4 f4 =>
    match s.σ with
    | some σ => do
      let hb ← readBind f4.1
      let r ← readEval dfltTable (flight4Reads s.coins) (flight4Reads₂ s.coins f4)
        (fun T => Receiver.onFlight4 T (fun _ => hb) s.coins (some h) (some f4))
      match r with
      | some lab =>
        match Receiver.flight5 s.coins σ (some lab) with
        | some f5 => return (some (.f5 f5), { s with phase := .wait6 lab, out := some (.f5 f5) })
        | none => return (none, s)
      | none => return (none, { s with phase := .aborted })
    | none => pure (none, s)
  | .wait6 lab, .f6 f6 =>
    match s.σ with
    | some σ => do
      let r ← readEval dfltTable (outputReads s.coins σ lab f6) (fun _ => ∅)
        (fun T => Receiver.output T s.coins σ (some lab) (some f6))
      match r with
      | some o => return (none, { s with phase := .done o })
      | none => return (none, s)
    | none => pure (none, s)
  | _, _ => pure (none, s)

/-- **The sender's reading step is `senderOn`**, against a machine that answers the reads from `T`
and `Hb`. -/
theorem runFrom_senderOnQ {ιI : Type} {I : ιI → Type} {M : Machine I (ROPorts P V)}
    {T : P.Table} {Hb : P.BindTable} {st : M.State} (h : AnswersReads M T Hb st) (s : SState P)
    (m : Flight P) : M.runFrom (senderOnQ s m) st = pure (senderOn T Hb s m, st) := by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases ph with
  | wait1 =>
    cases m with
    | f1 f1 =>
      simp only [senderOnQ, senderOn, Machine.runFrom_bind,
        runFrom_readEval h _ _ _ _ (fun _ h₁ => packetReads₂_congr f1 h₁)
          (fun _ h₁ h₂ => packet_congr c f1 h₁ h₂),
        pure_bind, runFrom_readBind h, Machine.runFrom_pure]
    | _ => rfl
  | wait3 L =>
    cases m with
    | f3 ρ =>
      simp only [senderOnQ, senderOn, Machine.runFrom_bind,
        runFrom_readEval h _ _ _ _ (fun _ h₁ => tagReads₂_congr c ρ h₁)
          (fun _ h₁ h₂ => tags_congr c ρ h₁ h₂),
        pure_bind, Machine.runFrom_pure]
    | _ => rfl
  | wait5 st' =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        simp only [senderOnQ, senderOn, Machine.runFrom_bind,
          runFrom_readEval h dfltTable (flight6Reads c st' f5) (fun _ => ∅)
            (fun T => Sender.flight6 T c msgs (some st') (some f5)) (fun _ _ => rfl)
            (fun _ h₁ _ => flight6_congr c msgs st' f5 h₁),
          pure_bind]
        cases Sender.flight6 T c msgs (some st') (some f5) <;> rfl
    | _ => rfl
  | done => cases m <;> rfl

/-- The sender processes `m`, reading the oracle. -/
noncomputable def sendProc {V : Type} (s : PState P) (m : Flight P) :
    ProbOracleComp (ROPorts P V) (NetR P × PState P) := do
  let r ← senderOnQ s.snd m
  return (r.1, { s with snd := r.2 })

/-- **The sender's processing is `senderOn`**, against a machine that answers the reads from `T`
and `Hb`. -/
theorem runFrom_sendProc {ιI : Type} {I : ιI → Type} {M : Machine I (ROPorts P V)}
    {T : P.Table} {Hb : P.BindTable} {st : M.State} (h : AnswersReads M T Hb st) (s : PState P)
    (m : Flight P) :
    M.runFrom (sendProc s m) st =
      pure (((senderOn T Hb s.snd m).1, { s with snd := (senderOn T Hb s.snd m).2 }), st) := by
  simp only [sendProc, Machine.runFrom_bind, runFrom_senderOnQ h, pure_bind, Machine.runFrom_pure]

/-- The receiver processes `m`, reading the oracle. -/
noncomputable def recvProc {V : Type} (s : PState P) (m : Flight P) :
    ProbOracleComp (ROPorts P V) (NetR P × PState P) := do
  let r ← receiverOnQ s.rcv m
  return (r.1, { s with rcv := r.2 })

/-- A network call of `π`. -/
noncomputable def netStep (C : Finset (Fin 2)) :
    (q : NetQ P) → PState P → ProbOracleComp (ROPorts P (Empty ⊕ LN P q)) (NetR P × PState P)
  | .deliver i, s =>
    if i ∈ C then pure (none, s)
    else if i = 0 then
      match s.rcv.out with
      | some m => sendProc s m
      | none => pure (none, s)
    else
      match s.rcv.phase with
      | .start => do
        let r ← receiverStartQ s.rcv
        return (r.1, { s with rcv := r.2 })
      | _ =>
        match s.snd.out with
        | some m => recvProc s m
        | none => pure (none, s)
  | .read i, s => pure (if i = 0 then s.snd.out else s.rcv.out, s)
  | .inject i m, s =>
    if i ∈ C then
      if i = 0 then
        let s' := { s with snd := { s.snd with out := some m } }
        if (1 : Fin 2) ∈ C then pure (none, s') else recvProc s' m
      else
        let s' := { s with rcv := { s.rcv with out := some m } }
        if (0 : Fin 2) ∈ C then pure (none, s') else sendProc s' m
    else pure (none, s)
  | .ro q, s => do
    let _ ← ProbOracleComp.query (spec := ROPorts P (Empty ⊕ LN P (.ro q)))
      (.inr ⟨q.toPort P, Function.Embedding.inr⟩)
    return (none, s)

/-- `recvProc`, unfolded. -/
theorem recvProc_eq {V : Type} (s : PState P) (m : Flight P) :
    recvProc (V := V) s m = do
      let r ← receiverOnQ s.rcv m
      return (r.1, { s with rcv := r.2 }) := rfl

/-- Delivering to an honest receiver that has not started: it starts. -/
theorem netStep_deliver_one_start {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∉ C) {s : PState P}
    (h : s.rcv.phase = .start) :
    netStep C (.deliver 1) s = do
      let r ← receiverStartQ s.rcv
      return (r.1, { s with rcv := r.2 }) := by
  obtain ⟨⟨c, σ, ph, out⟩, snd⟩ := s
  cases h
  simp only [netStep, ite_eq_right hC, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

/-- Delivering to an honest receiver that has started: it processes the sender's last flight. -/
theorem netStep_deliver_one {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∉ C) {s : PState P}
    (h : s.rcv.phase ≠ .start) :
    netStep C (.deliver 1) s = match s.snd.out with
      | some m => recvProc s m
      | none => pure (none, s) := by
  obtain ⟨⟨c, σ, ph, out⟩, snd⟩ := s
  cases ph <;> first | exact absurd rfl h |
    simp only [netStep, ite_eq_right hC, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

end Reading

/-! ### The machine -/

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P)

/-- **The protocol machine** `π P encS keyS κ C`: both honest parties, classical, calling the
plain random oracle. It does not depend on `κ`. -/
noncomputable def π (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (_κ : ℕ)
    (C : Finset (Fin 2)) :
    QMachine Empty (RO.lend P) (RO.reply P) (Sum.elim (LP P) (LN P))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P)) where
  State := PState P
  init := do
    let rc ← recvCoinsS P keyS
    let sc ← sendCoinsS P encS
    return ⟨RState.init rc, SState.init sc⟩
  handle
    | .inl (i, x) => fun s => pure (partyStep C i x s)
    | .inr q => fun s => netStep C q s

/-- **The batch oblivious transfer**: `π` composed with the plain random oracle. -/
noncomputable def batchOT (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QProtocol 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) (fun _ => Empty ⊕ Empty)
      (fun _ => LP P) (fun _ => LN P) :=
  fun κ C => (π P encS keyS κ C).comp (ro P)

end Machine

/-! ### Sanity checks -/

/-- The sender ignores flight 5 until it has its messages. -/
example (T : P.Table) (Hb : P.BindTable) (s : SState P) (st : P.Flight4 × P.L) (f5 : P.Flight5)
    (hp : s.phase = .wait5 st) (hm : s.msgs = none) : senderOn T Hb s (.f5 f5) = (none, s) := by
  obtain ⟨c, msgs, ph, out⟩ := s
  subst hp hm
  rfl

/-- The sender accepts only the first flight 1. -/
example (T : P.Table) (Hb : P.BindTable) (s : SState P) (L : P.Packet) (f1 : P.Flight1)
    (hp : s.phase = .wait3 L) : senderOn T Hb s (.f1 f1) = (none, s) := by
  obtain ⟨c, msgs, ph, out⟩ := s
  subst hp
  rfl

end EchoOT.BatchOTq
