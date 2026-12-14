module

public import EchoOT.BatchOTq.Receiver.Statement
public import EchoOT.BatchOT.Passive.Proofs.OracleDefs

/-!
# The hybrid machine `POuter₀` of the passive case

Every hybrid of the passive chain (`C = ∅`) after step 0b is the adversary, lifted past the party
port, in front of `POuter encS keyS H cfg := { POuter₀ encS keyS H with init := init₀ encS keyS H
cfg }` (plan PD2). `POuter₀` is one flat closed machine with the routed interface of `batchOT`
(`RLend P`, `RSpec P`), the register type `Empty ⊕ Empty` of `W₀P`, and no import.

## Eager content (plan PD1, audit B1)

With no party corrupted the network is authentic: `inject` is ignored, and every flight the parties
process is the other honest party's. So the honest content of flights 1–4, the receiver's decision
after flight 4, the receiver's correction and the pads of flight 6 and of the output are functions
of the tables and the coins, all drawn at `init`. `init₀ cfg = eagerOf H cfg <$> drawAll`: `drawAll`
draws every coin unconditionally, and the pure `eagerOf H cfg` computes the state from them.

* **No knob is a state field.** `keys`, `dec`, `hide`, `zero`, `emb`, `view`, `prog`, `corr`,
  `sel`, `lazyU` are fields of `PCfg` and are read by `eagerOf` only. No handler reads a knob.
* **No coin is a state field.** The state keeps the tables and the eager flight content; the key
  coins `kc`, the encryption coins, the pads, the tails, `b`, `r`, `Δ₀` and `η` are not kept.
* What the handlers must tell apart is stored as data:
  * `Eager.acc : Bool`: whether the receiver accepts flight 4 (`false` only with `dec = real`);
  * `PSt.corr : Option`: the correction `c` of flight 5 (`u = σ + c`), or `none` (drawn uniformly
    at the flight-5 activation, then stored);
  * `PSt.pad : Option`: the sender's flight-6 pads `O j s`, **indexed by the slot `s`**
    (`Y j h = msgs j h + O j (h + uⱼ)`), or `none` (drawn uniformly at the flight-6 activation,
    then stored);
  * `Eager.rPad : Option`: the receiver's output pads (`o j = Y j σⱼ + r j`), or `none` (the
    output is `select msgs σ`).

## Activations

The handlers read the tables only through the two gates: the main-table gate on `Eager.T`, the
packet-hash gate on `Eager.Hb`. Every classical activation is a private sample (`netC`) that does
not read the tables: the two reads that `π` makes with inputs that arrive late are eager too.

* The sender's flight-6 reads `T.out ζ j (h + uⱼ) λ_{h+uⱼ}((B r)ⱼ)` are the pads `O j s` at both
  slots `s`, read at `init` (`tablePad`).
* The receiver's output read `T.out ζ j (σⱼ + (σⱼ + π yⱼ)) yⱼ` is at slot `π yⱼ`, since
  `σⱼ + σⱼ = 0` in `ZMod 2`, and does not depend on `σ` (`readPad`).

Release conditions, as `netStep ∅` (`Protocol/Machine.lean`):

| Flight | Call | Phase, pending flight | Input |
| --- | --- | --- | --- |
| 1 | `deliver 1` | receiver `start` | none |
| 2 | `deliver 0` | sender `wait1`, receiver's last flight `f1` | none |
| 3 | `deliver 1` | receiver `wait2`, sender's last flight `f2` | none |
| 4 | `deliver 0` | sender `wait3`, receiver's last flight `f3` | none |
| 5 or abort | `deliver 1` | receiver `wait4`, sender's last flight `f4` | `σ` |
| 6 | `deliver 0` | sender `wait5`, receiver's last flight `f5` | `msgs` |
| output | `deliver 1` | receiver `wait6`, sender's last flight `f6` | `σ` |

Every other `deliver` is a no-op with reply `none`; `read i` returns party `i`'s last flight; the
adversary's party inputs are refused (`.inl none`) and `inject` is ignored.

## Main definitions

* `RPh`, `SPh`: payload-free phases. `Eager`, `PSt`: the state.
* `sendStep`, `recvStep`, `netC`, `inputP`, `pHandle`.
* `PCfg` and its knobs, `Draws`, `drawAll`, `eagerOf`, `init₀`, `POuter₀`, `POuter`.
* The configurations of the chain: `PCfg.h0` … `PCfg.h6`.

## Main results

* `POuter_handle`, `POuter₀_handle_inl`, `POuter₀_handle_adv`, `POuter₀_handle_net`,
  `POuter₀_handle_main`, `POuter₀_handle_bind`: the closed forms of the activations.
* `init₀_eval`: the initial law is `(drawAll …).eval.map (eagerOf H cfg)`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.Passive.Proofs Cslib
  Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable (P : Params)

/-! ### The state -/

/-- The receiver's phase, without payload. -/
inductive RPh : Type
  /-- Has not sent flight 1. -/
  | start
  /-- Sent flight 1. -/
  | wait2
  /-- Sent flight 3. -/
  | wait4
  /-- Sent flight 5. -/
  | wait6
  /-- Received flight 6; its output. -/
  | done (o : P.Output)
  /-- Rejected flight 4. -/
  | aborted

/-- The sender's phase, without payload. -/
inductive SPh : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Sent flight 2. -/
  | wait3
  /-- Sent flight 4. -/
  | wait5
  /-- Sent flight 6. -/
  | done

/-- **The eager content**, computed at `init` and never changed. -/
structure Eager : Type where
  /-- The main table: the table of every main-table gate. -/
  T : P.Table
  /-- The packet hash: the table of every packet-hash gate. -/
  Hb : P.BindTable
  /-- Flight 1. -/
  f1 : P.Flight1
  /-- The packet (flight 4's first component). -/
  L : P.Packet
  /-- The digest, flight 2. -/
  h : P.Flight2
  /-- The check seed, flight 3. -/
  ρ : P.Seed
  /-- The tags (flight 4's second component). -/
  tg : P.Check → ZMod 2 → ZMod 2
  /-- Whether the receiver accepts flight 4. -/
  acc : Bool
  /-- The output-map seed (flight 5's first component). -/
  ab : P.OutSeed
  /-- The output salt (flight 6's first component). -/
  ζ : P.OutSalt
  /-- The receiver's output pads `r j` (`o j = Y j σⱼ + r j`), or `none`: the output is
  `select msgs σ`. -/
  rPad : Option (Fin P.n → P.M)

/-- **The state of `POuter₀`**: the eager content, the two lazy slots, the inputs, the phases and
the last flights. -/
structure PSt : Type where
  /-- The eager content. -/
  e : Eager P
  /-- The correction `c` of flight 5 (`u = σ + c`); `none` until drawn at the flight-5
  activation. -/
  corr : Option (Fin P.n → ZMod 2)
  /-- The sender's flight-6 pads by slot (`Y j h = msgs j h + O j (h + uⱼ)`); `none` until drawn at
  the flight-6 activation. -/
  pad : Option (Fin P.n → ZMod 2 → P.M)
  /-- The receiver's choice, write-once. -/
  σ : Option P.Choice
  /-- The sender's pairs, write-once. -/
  msgs : Option P.Pairs
  /-- The receiver's phase. -/
  rph : RPh P
  /-- The sender's phase. -/
  sph : SPh
  /-- The receiver's last outgoing flight. -/
  rout : Option (Flight P)
  /-- The sender's last outgoing flight. -/
  sout : Option (Flight P)

variable {P}

/-- The start state on the eager content `e` with the slots `corr` and `pad`. -/
def PSt.start (e : Eager P) (corr : Option (Fin P.n → ZMod 2))
    (pad : Option (Fin P.n → ZMod 2 → P.M)) : PSt P :=
  ⟨e, corr, pad, none, none, .start, .wait1, none, none⟩

/-- The receiver's output on `query`, as `RState.output`. -/
def outputOf : RPh P → Option (OTOutput P.Output)
  | .done o => some (.delivered o)
  | .aborted => some .aborted
  | _ => none

/-! ### The activations -/

/-- **The sender processes `m`**, as `senderOn` on authentic flights: flight 2 on a flight 1,
flight 4 on a flight 3, flight 6 on a flight 5 once it has its pairs. -/
noncomputable def sendStep (s : PSt P) (m : Flight P) : ProbComp (NetR P × PSt P) :=
  match s.sph, m with
  | .wait1, .f1 _ => pure (some (.f2 s.e.h), { s with sph := .wait3, sout := some (.f2 s.e.h) })
  | .wait3, .f3 _ =>
    pure (some (.f4 (s.e.L, s.e.tg)), { s with sph := .wait5, sout := some (.f4 (s.e.L, s.e.tg)) })
  | .wait5, .f5 f5 =>
    match s.msgs with
    | some M => do
      let O ← drawOpt s.pad
      let f6 : P.Flight6 := (s.e.ζ, fun j h => M j h + O j (h + f5.2 j))
      return (some (.f6 f6), { s with pad := some O, sph := .done, sout := some (.f6 f6) })
    | none => pure (none, s)
  | _, _ => pure (none, s)

/-- **The receiver processes `m`**, as `receiverOn` on authentic flights: flight 3 on a flight 2;
flight 5 or the abort on a flight 4, once it has its choice; its output on a flight 6. -/
noncomputable def recvStep (s : PSt P) (m : Flight P) : ProbComp (NetR P × PSt P) :=
  match s.rph, m with
  | .wait2, .f2 _ => pure (some (.f3 s.e.ρ), { s with rph := .wait4, rout := some (.f3 s.e.ρ) })
  | .wait4, .f4 _ =>
    match s.σ with
    | some σ =>
      match s.e.acc with
      | true => do
        let c ← drawOpt s.corr
        let f5 : P.Flight5 := (s.e.ab, fun j => σ j + c j)
        return (some (.f5 f5), { s with corr := some c, rph := .wait6, rout := some (.f5 f5) })
      | false => pure (none, { s with rph := .aborted })
    | none => pure (none, s)
  | .wait6, .f6 f6 =>
    match s.σ with
    | some σ =>
      match s.e.rPad with
      | some r => pure (none, { s with rph := .done fun j => f6.2 j (σ j) + r j })
      | none =>
        match s.msgs with
        | some M => pure (none, { s with rph := .done (select M σ) })
        | none => pure (none, s)
    | none => pure (none, s)
  | _, _ => pure (none, s)

/-- **A classical network activation**, as `netStep ∅`: `deliver 0` has the sender process the
receiver's last flight; `deliver 1` starts the receiver or has it process the sender's last flight;
`read i` returns party `i`'s last flight; `inject` is ignored. -/
noncomputable def netC : NetQ P → PSt P → ProbComp (NetR P × PSt P)
  | .deliver i, s =>
    if i = 0 then
      match s.rout with
      | some m => sendStep s m
      | none => pure (none, s)
    else
      match s.rph with
      | .start => pure (some (.f1 s.e.f1), { s with rph := .wait2, rout := some (.f1 s.e.f1) })
      | _ =>
        match s.sout with
        | some m => recvStep s m
        | none => pure (none, s)
  | .read i, s => pure (if i = 0 then s.sout else s.rout, s)
  | .inject _ _, s => pure (none, s)
  | .ro _, s => pure (none, s)

/-- **A party input**, as `partyStep ∅`: the sender's `send` and the receiver's `choose` are
write-once; the receiver's `query` returns its output. -/
def inputP (i : Fin 2) (x : BatchInput P) (s : PSt P) : Option (OTOutput P.Output) × PSt P :=
  if i = 0 then
    match x, s.msgs with
    | .send M, none => (none, { s with msgs := some M })
    | _, _ => (none, s)
  else
    match x with
    | .choose σ =>
      match s.σ with
      | none => (none, { s with σ := some σ })
      | some _ => (none, s)
    | .query => (outputOf s.rph, s)
    | .send _ => (none, s)

variable (P) in
/-- The ports of the routed interface. -/
abbrev PIdx : Type := (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)

/-- **The activations of `POuter₀`**: the party port, the adversary's party inputs (refused), the
two gates, and the classical network activations (`netC`, sampled). -/
noncomputable def pHandle : (q : PIdx P) →
    StateT (PSt P) (ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P q)
      (fun _ : Empty => Empty) OracleSpec.empty)) (RSpec P q)
  | .inl (i, x) => fun s => pure (inputP i x s)
  | .inr (.inl _) => fun s => pure (.inl none, s)
  | .inr (.inr (.ro .mainQuery)) => fun s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
        (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl (mainGateOp P s.e.T Function.Embedding.inr))
    return (.inr none, s)
  | .inr (.inr (.ro .bindQuery)) => fun s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
        (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl (bindGateOp P s.e.Hb Function.Embedding.inr))
    return (.inr none, s)
  | .inr (.inr (.deliver i)) => fun s =>
    (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.deliver i) s)
  | .inr (.inr (.read i)) => fun s =>
    (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.read i) s)
  | .inr (.inr (.inject i m)) => fun s =>
    (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.inject i m) s)

/-! ### Knobs -/

/-- The keys of the prescribed cells. -/
inductive KeysMode : Type
  /-- The honest key on branch `bᵢ`, the uniform `K i a` on the other branch. -/
  | sel
  /-- Both keys uniform. -/
  | uniform
  deriving DecidableEq

/-- The receiver's state after flight 4. -/
inductive DecMode : Type
  /-- From decryption and the checks (`Receiver.labels`, `Receiver.accepts`). -/
  | real
  /-- The true labels `rᵢ + bᵢ Δ`; it accepts. -/
  | truth
  deriving DecidableEq

/-- The correction of flight 5. -/
inductive CorrMode : Type
  /-- `π (B lab)` from the receiver's labels, eager. -/
  | labels
  /-- A uniform coin, eager. -/
  | unif
  /-- A uniform coin drawn at the flight-5 activation. -/
  | lazy
  deriving DecidableEq

/-- Where the tags and the sender's flight-6 pads come from. -/
inductive ViewMode : Type
  /-- Read from the table (honest). -/
  | table
  /-- The uniform `W` (tags at hidden inputs) and `U` (pads), from the coins. -/
  | state
  deriving DecidableEq

variable (P) in
/-- **The configuration of a hybrid.** Every knob is read by `eagerOf` only. -/
structure PCfg : Type where
  /-- The four address cells of every row prescribed at `init` (`true`), or not (`false`). -/
  prog : Bool
  /-- The prescribed keys. -/
  keys : KeysMode
  /-- The receiver's state after flight 4. -/
  dec : DecMode
  /-- The rows whose two tails are replaced. -/
  hide : Finset P.Row
  /-- Zero labels in the packet. -/
  zero : Bool
  /-- The correction of flight 5. -/
  corr : CorrMode
  /-- The hidden cells of the table carry `(W, U)`. -/
  emb : Bool
  /-- Where the tags and the flight-6 pads come from. -/
  view : ViewMode
  /-- The receiver's output is `select msgs σ` (`true`) or read through its pads (`false`). -/
  sel : Bool
  /-- The flight-6 pads are drawn at the flight-6 activation. -/
  lazyU : Bool

/-! ### The initial law -/

variable (P) in
/-- **All coins of a hybrid**, drawn at `init`; each configuration uses some of them. -/
structure Draws (H : RowHiding P) : Type where
  /-- The initial main table. -/
  T₀ : P.Table
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The flight-1 nonce: per row `tᵢ`, the pads `d_{i,·}` and `z_{i,·}`. -/
  n : FirstNonce P
  /-- The receiver's raw choice. -/
  b : P.Row → ZMod 2
  /-- The receiver's key coins. -/
  kc : P.Row → P.KeyCoins
  /-- Uniform keys, two per row. -/
  K : P.Row → ZMod 2 → P.Key
  /-- The check seed. -/
  ρ : P.Seed
  /-- The output-map seed. -/
  ab : P.OutSeed
  /-- The sender's coins. -/
  sc : SendCoins P
  /-- The replacement tails, two per row. -/
  tl : P.Row → ZMod 2 → H.Tail
  /-- A uniform correction. -/
  c : Fin P.n → ZMod 2
  /-- Uniform tag bits. -/
  W : P.Check → ZMod 2 → ZMod 2
  /-- Uniform flight-6 pads, by slot. -/
  U : Fin P.n → ZMod 2 → P.M

section Init

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- **The coins**: uniform, except the key coins (drawn by `keyS` for every row) and the sender's
encryption coins (by `encS`, inside `sendCoinsS`). -/
noncomputable def drawAll (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) : ProbComp (Draws P H) := do
  let T₀ ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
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
  return ⟨T₀, Hb, n, b, kc, K, ρ, ab, sc, tl, c, W, U⟩

end Init

/-- The sender's flight-6 pads read from the table `T`: `O j s = T.out ζ j s λ_s((B r)ⱼ)` with
`Δ = Δ₀ + Γ` (`Sender.flight6` at slot `s = h + uⱼ`). -/
def tablePad (T : P.Table) (sc : SendCoins P) (ρ : P.Seed) (ab : P.OutSeed) :
    Fin P.n → ZMod 2 → P.M :=
  fun j s => T.out sc.ζ j s (lam P.π (Sender.delta T sc ρ) s (mix (P.outRow ab j) sc.r))

/-- The receiver's correction from its labels: `cⱼ = π ((B lab)ⱼ)`. -/
def labCorr (ab : P.OutSeed) (lab : P.Row → P.L) : Fin P.n → ZMod 2 :=
  fun j => P.π (mix (P.outRow ab j) lab)

/-- The receiver's output pads from its labels: `r j = T.out ζ j (π yⱼ) yⱼ`, `yⱼ = (B lab)ⱼ`
(`Receiver.output` at slot `σⱼ + (σⱼ + π yⱼ) = π yⱼ`). -/
def readPad (T : P.Table) (ζ : P.OutSalt) (ab : P.OutSeed) (lab : P.Row → P.L) :
    Fin P.n → P.M :=
  fun j => T.out ζ j (P.π (mix (P.outRow ab j) lab)) (mix (P.outRow ab j) lab)

/-- The receiver's coins of the draws: the raw choice, the key coins, the pads of branch `bᵢ` of
the nonce (unused after flight 1), the seeds. -/
def Draws.rc {H : RowHiding P} (d : Draws P H) : RecvCoins P :=
  ⟨d.b, d.kc, fun i => (d.n i).2.2 (d.b i), fun i => (d.n i).2.1 (d.b i), d.ρ, d.ab⟩

/-- The keys of the prescribed cells on the setup of `T`. -/
def Draws.keys {H : RowHiding P} (d : Draws P H) (T : P.Table) (m : KeysMode) :
    P.Row → ZMod 2 → P.Key :=
  match m with
  | .sel => fun i a => if a = d.b i then P.pubKey (T.setup i) (d.kc i) else d.K i a
  | .uniform => d.K

/-- The table of configuration `cfg`: prescribed or not, then embedded or not. -/
def Draws.table {H : RowHiding P} (d : Draws P H) (cfg : PCfg P) : P.Table :=
  let T1 := if cfg.prog then
      programFirst d.T₀ (firstFlight d.n) (firstPads d.n) (d.keys d.T₀ cfg.keys)
    else d.T₀
  if cfg.emb then Oracle.embT d.sc.η d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U T1 else T1

/-- **The state of configuration `cfg` from the draws `d`** (pure). -/
def eagerOf (H : RowHiding P) (cfg : PCfg P) (d : Draws P H) : PSt P :=
  let T := d.table cfg
  let f1 := firstFlight d.n
  let L := tailPacket H cfg.hide T d.sc f1
    (if cfg.zero then fun _ _ => 0 else honestLabels d.sc) d.tl
  let h := d.Hb L
  let tg := match cfg.view with
    | .table => Sender.tags T d.sc d.ρ
    | .state => hiddenTags (T.checkExp d.ρ) (fun j => T.bit d.sc.η d.ρ j 0 0) d.W
  let lab := match cfg.dec with
    | .real => Receiver.labels T d.rc d.ρ L
    | .truth => trueLabels d.sc d.b (Sender.delta T d.sc d.ρ)
  let acc := match cfg.dec with
    | .real => Receiver.accepts T d.Hb d.rc h (L, tg)
    | .truth => true
  let corr := match cfg.corr with
    | .labels => some (labCorr d.ab lab)
    | .unif => some d.c
    | .lazy => none
  let O := match cfg.view with
    | .table => tablePad T d.sc d.ρ d.ab
    | .state => d.U
  PSt.start ⟨T, d.Hb, f1, L, h, d.ρ, tg, acc, d.ab, d.sc.ζ,
      if cfg.sel then none else some (readPad T d.sc.ζ d.ab lab)⟩
    corr (if cfg.lazyU then none else some O)

/-! ### The machine -/

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

variable (P)

/-- **The initial law of configuration `cfg`.** -/
noncomputable def init₀ (cfg : PCfg P) : ProbComp (PSt P) :=
  eagerOf H cfg <$> drawAll P encS keyS H

/-- The configuration after step 0b: the cells prescribed with the honest key on `bᵢ`, decryption,
honest packet, tags and pads from the table, the correction from the labels, the output by reads. -/
def PCfg.h0 : PCfg P :=
  ⟨true, .sel, .real, ∅, false, .labels, false, .table, false, false⟩

/-- **The hybrid machine.** Its own `init` is that of `PCfg.h0`; the hybrids replace it
(`POuter`). -/
noncomputable def POuter₀ :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := PSt P
  init := init₀ P encS keyS H (PCfg.h0 P)
  handle := pHandle

/-- **The hybrid of configuration `cfg`.** -/
noncomputable def POuter (cfg : PCfg P) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  { POuter₀ P encS keyS H with init := init₀ P encS keyS H cfg }

variable {P}

/-- The initial law of a hybrid, as the image of the draws. -/
theorem init₀_eval (cfg : PCfg P) :
    (init₀ P encS keyS H cfg).eval = (drawAll P encS keyS H).eval.map (eagerOf H cfg) :=
  ProbComp.eval_map _ _

/-- Every hybrid has the activations of `POuter₀`. -/
theorem POuter_handle (cfg : PCfg P) :
    (POuter P encS keyS H cfg).handle = (POuter₀ P encS keyS H).handle := rfl

/-- A party input is `inputP`. -/
theorem POuter₀_handle_inl (i : Fin 2) (x : BatchInput P) (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inl (i, x))).run s = pure (inputP i x s) := rfl

/-- An adversary's party input is refused. -/
theorem POuter₀_handle_adv (i : Fin 2) (x : BatchInput P) (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inl (i, x)))).run s = pure (.inl none, s) := rfl

/-- A `deliver` is a sample of `netC`. -/
theorem POuter₀_handle_deliver (i : Fin 2) (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inr (.deliver i)))).run s =
      (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.deliver i) s) := rfl

/-- A `read` is a sample of `netC`. -/
theorem POuter₀_handle_read (i : Fin 2) (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inr (.read i)))).run s =
      (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.read i) s) := rfl

/-- An `inject` is a sample of `netC`. -/
theorem POuter₀_handle_inject (i : Fin 2) (m : Flight P) (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inr (.inject i m)))).run s =
      (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.inject i m) s) := rfl

/-- The main-table gate is the XOR gate of `mainFun P s.e.T`. -/
theorem POuter₀_handle_main (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inr (.ro .mainQuery)))).run s =
      (ProbOracleComp.query
        (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
          (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (mainGateOp P s.e.T Function.Embedding.inr)) >>= fun _ => pure (.inr none, s)) :=
  rfl

/-- The packet-hash gate is the XOR gate of `bindFun P s.e.Hb`. -/
theorem POuter₀_handle_bind (s : PSt P) :
    ((POuter₀ P encS keyS H).handle (.inr (.inr (.ro .bindQuery)))).run s =
      (ProbOracleComp.query
        (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
          (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (bindGateOp P s.e.Hb Function.Embedding.inr)) >>= fun _ => pure (.inr none, s)) :=
  rfl

/-- **A pure activation that does not touch a lazy slot intertwines with the kernel filling it.**
For the kernel `s ↦ (𝒰 Z).map (fill s)` from `c₂` to `c₁`: an activation that returns `g s` with
no call, and commutes with `fill`, is a kernel step (used by steps 4 and 6, `kstep4`, `kstep6`). -/
theorem kstep_pure_fill {Z : Type} [Fintype Z] [Nonempty Z] (c₁ c₂ : PCfg P)
    (fill : PSt P → Z → PSt P) (q : PIdx P) (s : PSt P) (g : PSt P → RSpec P q × PSt P)
    (hg : ∀ s₁, ((POuter₀ P encS keyS H).handle q).run s₁ = pure (g s₁))
    (hK : ∀ z, g (fill s z) = ((g s).1, fill (g s).2 z)) :
    Receiver.Bind.KStep (POuter P encS keyS H c₁) (POuter P encS keyS H c₂)
      (fun s => (Cslib.Probability.PMF.uniformOfFintype Z).map (fill s)) q s := by
  intro τ oracle t
  have h1 : ∀ s₁ : PSt P, ProbOracleComp.runWith oracle
      (((POuter P encS keyS H c₁).handle q).run s₁) t = PMF.pure (g s₁, t) := fun s₁ =>
    (congrArg (fun p => ProbOracleComp.runWith oracle p t) (hg s₁)).trans
      (ProbOracleComp.runWith_pure _ _ _)
  have h2 : ProbOracleComp.runWith oracle
      (((POuter P encS keyS H c₂).handle q).run s) t = PMF.pure (g s, t) :=
    (congrArg (fun p => ProbOracleComp.runWith oracle p t) (hg s)).trans
      (ProbOracleComp.runWith_pure _ _ _)
  calc _ = ((Cslib.Probability.PMF.uniformOfFintype Z).map (fill s)).bind
        (fun s₁ => PMF.pure (g s₁, t)) := congrArg _ (funext h1)
    _ = (Cslib.Probability.PMF.uniformOfFintype Z).map
        fun z => (((g s).1, fill (g s).2 z), t) := by
        simp only [PMF.bind_map, Function.comp_def, hK]
        rw [← PMF.bind_pure_comp]
        rfl
    _ = (PMF.pure (g s, t)).bind fun x =>
        ((Cslib.Probability.PMF.uniformOfFintype Z).map (fill x.1.2)).map
          fun s₁ => ((x.1.1, s₁), x.2) := by
        rw [PMF.pure_bind]
        simp only [PMF.map_comp]
        rfl
    _ = _ := congrArg (fun p => PMF.bind p _) h2.symm

end Machine

/-! ### The configurations of the chain -/

namespace PCfg

variable (P)

/-- After step 1: the receiver holds the true labels and accepts. -/
def h1 : PCfg P := ⟨true, .sel, .truth, ∅, false, .labels, false, .table, false, false⟩

/-- After step 1b: the output is `select msgs σ`. -/
def h1b : PCfg P := ⟨true, .sel, .truth, ∅, false, .labels, false, .table, true, false⟩

/-- After step 2: both prescribed keys uniform. Also `tails ∅`. -/
def h2 : PCfg P := ⟨true, .uniform, .truth, ∅, false, .labels, false, .table, true, false⟩

/-- Step 3: the rows of `R` with both tails replaced. -/
def tails (R : Finset P.Row) : PCfg P :=
  ⟨true, .uniform, .truth, R, false, .labels, false, .table, true, false⟩

/-- After step 3: every row hidden. -/
def h3 [Fintype P.Row] : PCfg P := tails P Finset.univ

/-- Step 4, first part: zero labels in the packet. -/
def h4z : PCfg P := ⟨true, .uniform, .truth, Finset.univ, true, .labels, false, .table, true, false⟩

/-- Step 4, second part: the correction a uniform coin. -/
def h4u : PCfg P := ⟨true, .uniform, .truth, Finset.univ, true, .unif, false, .table, true, false⟩

/-- After step 4: the correction drawn at the flight-5 activation. -/
def h4 : PCfg P := ⟨true, .uniform, .truth, Finset.univ, true, .lazy, false, .table, true, false⟩

/-- After step 5a: tags and pads from `(W, U)`, embedded in the table. -/
def h5a : PCfg P := ⟨true, .uniform, .truth, Finset.univ, true, .lazy, true, .state, true, false⟩

/-- After step 5: the table not embedded. -/
def h5 : PCfg P := ⟨true, .uniform, .truth, Finset.univ, true, .lazy, false, .state, true, false⟩

/-- Step 6, first part: the cells not prescribed. -/
def h6p : PCfg P := ⟨false, .uniform, .truth, Finset.univ, true, .lazy, false, .state, true, false⟩

/-- After step 6: the flight-6 pads drawn at the flight-6 activation. The final hybrid. -/
def h6 : PCfg P := ⟨false, .uniform, .truth, Finset.univ, true, .lazy, false, .state, true, true⟩

end PCfg

end EchoOT.BatchOTq.Passive
