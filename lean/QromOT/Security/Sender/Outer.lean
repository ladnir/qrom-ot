module

public import QromOT.Security.Sender.Hash
public import QromOT.Security.Receiver.World
public import QromOT.Algebra.Sender.Proofs.BadWeightEvents

/-!
# The hybrid machine `SOuter₀` of the corrupt-sender case

Every hybrid 1–11 of the corrupt-sender chain is `(SOuter keyS scfg cfg).comp H`, where `H` exports
the packet-hash interface of `Sender/Hash.lean` (`hashTable P`, or stream 1's
`forget TableOracle`/`forget ExtractableOracle`), and
`SOuter keyS scfg cfg := { SOuter₀ keyS scfg with init := init₀ keyS cfg }` (plan D1).
`SOuter₀` imports the hash interface and exports the routed interface of `batchOT` with the sender
corrupted (`RLend P`, `RSpec P`), as the flat real world `W₀S`.

## State: knobs and core

The state is `Knobs × Core P`.

* `Knobs` holds the two knobs that the handlers read at the decision: `back` (`honest`, `mixed`,
  `sim`) and `consistent`. The handlers never change them.
* Every other knob of `HybCfg` is realised by the initial law of a core field, written by
  `init₀ cfg` and *consumed* at its activation:
  * `prog`: `Core.prog` (`true`: the four cells per row are programmed at the flight-1
    activation; `false`: they were programmed at `init`); reset to `false` at flight 1;
  * `refresh`, `vLazy`: `Core.vS : VSlot P` (`off`, `eager v`, `lazy`); reset to `off` at
    flight 3;
  * `opp`: `Core.K` (`some K`: uniform opposite keys; `none`: honest opposite keys);
  * `bLazy`: `Core.b` and `Core.ab` (`none`: drawn at the decision).

  A knob that differs between the two sides of an oracle step (`prog` at step 11, `refresh` at
  steps 2 and 10) must not survive its trigger: `HandlerCoupled.Post` asks for equal states after
  it. Consuming the field at the trigger gives that.

## Activations

A classical activation is one call of the hash interface (`callH`: none, `extract h` at the
flight-3 activation, or `read f4.1` at the decision), then a private sample (`ProbComp`) that
computes the reply and the new core (`netStepC`). With `hashTable P` the call is answered by
`tableAns Hb`, so the composite's activation is a sample of `netStepC` (`SFix_comp_handle`).

* **Front** (flights 1–3 and the gates): `front1` (flight 1, the pending programming),
  `front3` (flight 3: the extracted `e`, the refresh, `flag₁`, the cut record), the main-table
  gate on `Core.T`, the packet-hash gate forwarded to `H`'s `query`.
* **Back** (the decision, flight 6, the party port): `decision` (the read value `y`, lazy `b` and
  `ab`, `mark`, `flag₁` again, `flag₂`, the back end `honestDecide`/`simDecide`/mixed),
  `flight6Core`, `inputCore`.

With the knobs at the values of hybrid 1 the receiver is the real `receiverOn`, with flight 1 read
from the nonce, the decision's checks given as `honestState`, and the hash value of the read in
place of `Hb f4.1`.

## Main definitions

* `HybCfg`, `Knobs`, `VSlot`, `SimFin`, `Core`, `Draws`, `drawAll`, `coreOf`, `initCore`, `init₀`.
* `front1`, `front3`, `decision`, `honestDecide`, `simDecide`, `flight6Core`, `inputCore`,
  `recvCall`, `recvStep`, `netCall`, `netStepC`, `coreHandle`.
* `SOuter₀`, `SOuter`: the hybrid machine.
* `SFix keyS scfg kn cfg`: the core machine with the knobs `kn` fixed (a proof device, state
  `Core P`); `SFlat keyS scfg kn cfg`: its composite with `hashTable P`, written flat.
* The configurations of the chain: `HybCfg.h1` … `HybCfg.h11`.

## Main results

* `SOuter_comp_run`: `(SOuter cfg).comp H` runs as `(SFix cfg.knobs cfg).comp H`, for every
  closed `H`.
* `SFix_comp_handle`, `SFix_comp_eq`: `(SFix kn cfg).comp (hashTable P)` is `SFlat kn cfg`, port
  by port.
* `SOuter_comp_hashTable_run`: `(SOuter cfg).comp (hashTable P)` runs as `SFlat cfg.knobs cfg`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

/-! ### Knobs -/

/-- Where the four address-oracle cells of every row are programmed. -/
inductive Prog : Type
  /-- At time zero (`init`). -/
  | init
  /-- At the flight-1 activation. -/
  | boundary
  deriving DecidableEq

/-- The opposite key of every row. -/
inductive Opp : Type
  /-- Uniform. -/
  | uniform
  /-- Honest, with known coins. -/
  | honest
  deriving DecidableEq

/-- The receiver's back end at the decision. -/
inductive BackKind : Type
  /-- The honest receiver (`honestState`, `Receiver.flight5`, `Receiver.output`). -/
  | honest
  /-- The simulator's back end on statistically bad histories (`badAt`), the honest one
  elsewhere. -/
  | mixed
  /-- The simulator's back end (`simAccept`, uniform `u`, `simPairs`). -/
  | sim
  deriving DecidableEq

/-- The configuration of a hybrid. -/
structure HybCfg : Type where
  /-- Where the cells are programmed. -/
  prog : Prog
  /-- Whether the seed slice at `ρ` is refreshed at the flight-3 activation. -/
  refresh : Bool
  /-- The opposite keys. -/
  opp : Opp
  /-- Whether the fresh slice is drawn at the flight-3 activation (else at `init`). -/
  vLazy : Bool
  /-- Whether `b` and `ab` are drawn at the decision (else at `init`). -/
  bLazy : Bool
  /-- The back end. -/
  back : BackKind
  /-- Whether the receiver also rejects an opening other than the extracted packet. -/
  consistent : Bool

/-- The knobs that the handlers read. -/
structure Knobs : Type where
  /-- The back end. -/
  back : BackKind
  /-- The consistency requirement. -/
  consistent : Bool
  deriving DecidableEq

/-- The knobs of a configuration that the handlers read. -/
def HybCfg.knobs (cfg : HybCfg) : Knobs := ⟨cfg.back, cfg.consistent⟩

/-! ### The core state -/

variable (P : Params)

/-- The refresh slot: no refresh pending, a fresh slice drawn at `init`, or one to draw at the
flight-3 activation. -/
inductive VSlot : Type
  /-- No refresh pending. -/
  | off
  /-- The fresh slice, drawn at `init`. -/
  | eager (v : P.Table)
  /-- The fresh slice is drawn at the flight-3 activation. -/
  | lazy

/-- What the `sim` back end keeps after flight 5: the correction `u`, the class `D` and the
output labels `y*`. -/
structure SimFin : Type where
  /-- The uniform correction of flight 5. -/
  u : Fin P.n → ZMod 2
  /-- The class `D` (`findClass`, `0` if none). -/
  D : P.L
  /-- The output labels `y*` (`outLabel`). -/
  ystar : Fin P.n → P.L

/-- **The core state of the hybrid machine.** -/
structure Core : Type where
  /-- The current main table: the table of every main-table query and of the receiver. -/
  T : P.Table
  /-- The flight-1 programming is pending (knob `prog = boundary`); reset at flight 1. -/
  prog : Bool
  /-- The refresh slot (knobs `refresh`, `vLazy`); reset to `off` at flight 3. -/
  vS : VSlot P
  /-- The flight-1 nonce: per row `tᵢ`, the pads `d_{i,·}` and `z_{i,·}`. -/
  n : FirstNonce P
  /-- The raw choice; `none` until the decision when drawn lazily (knob `bLazy`). -/
  b : Option (P.Row → ZMod 2)
  /-- The key coins of both branches of every row. -/
  k : P.Row × ZMod 2 → P.KeyCoins
  /-- The uniform opposite keys (knob `opp = uniform`); `none` for honest opposite keys. -/
  K : Option (P.Row → P.Key)
  /-- The check seed. -/
  ρ : P.Seed
  /-- The output-map seed; `none` until the decision when drawn lazily (knob `bLazy`). -/
  ab : Option P.OutSeed
  /-- The receiver's choice, once the environment gave it. -/
  σ : Option P.Choice
  /-- The receiver's phase, as `RState.phase`. -/
  phase : RPhase P
  /-- The receiver's last outgoing flight. -/
  out : Option (Flight P)
  /-- The corrupted sender's last injected flight. -/
  sOut : Option (Flight P)
  /-- The cut record `(h_S, e_S)`: the digest and the extracted packet, set at flight 3. -/
  cut : Option (P.Flight2 × Option P.Packet)
  /-- The decision record: the opening of flight 4 and the read hash value `y`. -/
  dec : Option (P.Flight4 × BitVec P.wb)
  /-- The ghost of steps 5 and 8: a valid digest read at an opening other than `e_S`. -/
  mark : Bool
  /-- The first flag of step 6: `ZeroAt ∨ SepAt` at `e_S`, on the late table. -/
  flag₁ : Bool
  /-- The second flag of step 6: `RankAt`, at the opening, with `b` and `ab`. -/
  flag₂ : Bool
  /-- What the `sim` back end keeps after flight 5. -/
  fin : Option (SimFin P)

/-- The state of `SOuter₀`. -/
abbrev OState : Type := Knobs × Core P

variable {P}

/-- The extracted packet of the cut record (`none` before the cut). -/
def Core.eS (c : Core P) : Option P.Packet :=
  match c.cut with
  | some (_, e) => e
  | none => none

/-- The key coins, curried. -/
def Core.coins (c : Core P) : P.Row → ZMod 2 → P.KeyCoins := fun i a => c.k (i, a)

/-- The coins of the old games (`SimCoins`) with raw choice `b` and output-map seed `ab`; the
correction is `0` (the `sim` back end draws its own). -/
def Core.sc (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed) : SimCoins P :=
  ⟨c.n, b, c.k, c.ρ, ab, 0⟩

/-- The keys written in the four cells of every row on the setup of `T`: honest on both
branches, or, with uniform opposite keys `K`, honest on branch `bᵢ` and `Kᵢ` on the other. -/
def keysOf (T : P.Table) (b : Option (P.Row → ZMod 2)) (k : P.Row × ZMod 2 → P.KeyCoins)
    (K : Option (P.Row → P.Key)) : P.Row → ZMod 2 → P.Key := fun i a =>
  match K with
  | none => P.pubKey (T.setup i) (k (i, a))
  | some K => if a = (b.getD 0) i then P.pubKey (T.setup i) (k (i, a)) else K i

/-- The receiver's output on `query`, as `RState.output`. -/
def outputOf : RPhase P → Option (OTOutput P.Output)
  | .done o => some (.delivered o)
  | .aborted => some .aborted
  | _ => none

/-! ### The initial law -/

variable (P) in
/-- All coins of a hybrid, drawn at `init`; each configuration uses some of them. -/
structure Draws : Type where
  /-- The initial main table. -/
  T₀ : P.Table
  /-- The fresh slice. -/
  v : P.Table
  /-- The flight-1 nonce. -/
  n : FirstNonce P
  /-- The raw choice. -/
  b : P.Row → ZMod 2
  /-- The key coins of both branches. -/
  k : P.Row × ZMod 2 → P.KeyCoins
  /-- The uniform opposite keys. -/
  K : P.Row → P.Key
  /-- The check seed. -/
  ρ : P.Seed
  /-- The output-map seed. -/
  ab : P.OutSeed

section Init

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- The coins: uniform, except the key coins, drawn by `keyS` for every row and branch. -/
noncomputable def drawAll (keyS : ProbComp P.KeyCoins) : ProbComp (Draws P) := do
  let T₀ ← ProbComp.uniform P.Table
  let v ← ProbComp.uniform P.Table
  let n ← ProbComp.uniform (FirstNonce P)
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let k ← samplePi keyS
  let K ← ProbComp.uniform (P.Row → P.Key)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  return ⟨T₀, v, n, b, k, K, ρ, ab⟩

end Init

/-- The initial core of configuration `cfg` from the coins `d`. It does not read `cfg.back` and
`cfg.consistent`. -/
def coreOf (cfg : HybCfg) (d : Draws P) : Core P :=
  let K : Option (P.Row → P.Key) :=
    match cfg.opp with
    | .uniform => some d.K
    | .honest => none
  let b : Option (P.Row → ZMod 2) := if cfg.bLazy then none else some d.b
  { T := match cfg.prog with
      | .init => programFirst d.T₀ (firstFlight d.n) (firstPads d.n) (keysOf d.T₀ b d.k K)
      | .boundary => d.T₀
    prog := match cfg.prog with
      | .init => false
      | .boundary => true
    vS := if cfg.refresh then (if cfg.vLazy then .lazy else .eager d.v) else .off
    n := d.n
    b := b
    k := d.k
    K := K
    ρ := d.ρ
    ab := if cfg.bLazy then none else some d.ab
    σ := none
    phase := .start
    out := none
    sOut := none
    cut := none
    dec := none
    mark := false
    flag₁ := false
    flag₂ := false
    fin := none }

section Init

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- The initial law of the core. -/
noncomputable def initCore (keyS : ProbComp P.KeyCoins) (cfg : HybCfg) : ProbComp (Core P) :=
  coreOf cfg <$> drawAll P keyS

variable (P) in
/-- **The initial law of `SOuter cfg`**: the knobs of `cfg`, and the core of `cfg`. -/
noncomputable def init₀ (keyS : ProbComp P.KeyCoins) (cfg : HybCfg) : ProbComp (OState P) :=
  (fun d => (cfg.knobs, coreOf cfg d)) <$> drawAll P keyS

end Init

/-! ### The front: flights 1 and 3 -/

/-- **Flight 1**, at the receiver's first `deliver 1`: flight 1 is read from the nonce; the four
cells of every row are programmed if that is pending. -/
def front1 (c : Core P) : NetR P × Core P :=
  let f1 := firstFlight c.n
  let T := if c.prog then programFirst c.T f1 (firstPads c.n) (keysOf c.T c.b c.k c.K) else c.T
  (some (.f1 f1), { c with T := T, prog := false, phase := .wait2, out := some (.f1 f1) })

/-- The fresh slice of the refresh: none, the eager one, or a uniform draw. -/
noncomputable def drawSlice [Nonempty P.Table] : VSlot P → ProbComp (Option P.Table)
  | .off => pure none
  | .eager v => pure (some v)
  | .lazy => some <$> ProbComp.uniform P.Table

/-- The table after the refresh of the seed slice at `ρ` by `v`, if any. -/
def refreshT (ρ : P.Seed) (T : P.Table) : Option P.Table → P.Table
  | none => T
  | some v => (P.seedSlice ρ).piecewise v T

open Classical in
/-- **Flight 3**, on the digest `h`, after the extraction returned `e`: the refresh (the slice
drawn now if lazy), `flag₁` on the late table, the cut record. The reply is `f3 ρ`, as
`Receiver.flight3`. -/
noncomputable def front3 [Nonempty P.Table] (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    ProbComp (NetR P × Core P) := do
  let v ← drawSlice c.vS
  let T := refreshT c.ρ c.T v
  return (some (.f3 c.ρ),
    { c with
      T := T
      vS := .off
      cut := some (h, e)
      flag₁ := c.flag₁ || decide (ZeroAt T c.ρ c.coins e ∨ SepAt T c.ρ c.coins e)
      phase := .wait4 h
      out := some (.f3 c.ρ) })

/-! ### The back: the decision, flight 6, the party port -/

/-- The honest back end at the decision, from the core `c₁` (with `b`, `ab` and the flags set):
the checks `honestState` with the receiver's coins `rc`, then flight 5 or the abort, as
`receiverOn`. -/
def honestDecide (c₁ : Core P) (rc : RecvCoins P) (consistent : Bool) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) : NetR P × Core P :=
  match honestState c₁.T rc consistent c₁.eS (some h) (some f4) y with
  | some lab =>
    match Receiver.flight5 rc σ (some lab) with
    | some f5 => (some (.f5 f5), { c₁ with phase := .wait6 lab, out := some (.f5 f5) })
    | none => (none, c₁)
  | none => (none, { c₁ with phase := .aborted })

/-- The simulator's back end at the decision: `simAccept` with the coins `s`; on acceptance a
uniform correction `u`, flight 5 `(ab, u)`, and the class and output labels for flight 6. -/
noncomputable def simDecide (scfg : SimConfig P) (c₁ : Core P) (s : SimCoins P) (consistent : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) : ProbComp (NetR P × Core P) :=
  if simAccept c₁.T s consistent c₁.eS (some h) (some f4) y = true then do
    let u ← ProbComp.uniform (Fin P.n → ZMod 2)
    let V := c₁.T.viewAt f4.1.1 s.ρ
    let fin : SimFin P := ⟨u, (findClass scfg V s.coins f4 s.b).getD 0, outLabel V s.coins f4 s.b
        s.ab⟩
    return (some (.f5 (s.ab, u)),
      { c₁ with phase := .wait6 0, out := some (.f5 (s.ab, u)), fin := some fin })
  else pure (none, { c₁ with phase := .aborted })

open Classical in
/-- **The decision**, on flight 4 `f4` after the digest `h`, with the choice `σ` and the hash
value `y` read at the opening: `b` and `ab` (drawn now if lazy), the ghost `mark`, the flags, the
decision record, then the back end of the knobs. -/
noncomputable def decision [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    ProbComp (NetR P × Core P) := do
  let b ← drawOpt c.b
  let ab ← drawOpt c.ab
  let s := c.sc b ab
  let c₁ : Core P :=
    { c with
      b := some b
      ab := some ab
      dec := some (f4, y)
      mark := c.mark || decide (y = h ∧ c.eS ≠ some f4.1)
      flag₁ := c.flag₁ || decide (ZeroAt c.T c.ρ c.coins c.eS ∨ SepAt c.T c.ρ c.coins c.eS)
      flag₂ := c.flag₂ || decide (RankAt c.T c.ρ c.coins b ab (some f4)) }
  match kn.back with
  | .honest => pure (honestDecide c₁ s.recv kn.consistent h f4 σ y)
  | .sim => simDecide scfg c₁ s kn.consistent h f4 y
  | .mixed =>
    if badAt c₁.T s (some f4) then simDecide scfg c₁ s kn.consistent h f4 y
    else pure (honestDecide c₁ s.recv kn.consistent h f4 σ y)

/-- **Flight 6**, at phase `wait6 lab`, with the choice `σ`: the simulator's output if the `sim`
back end decided, else the honest `Receiver.output`. -/
def flight6Core (c : Core P) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    NetR P × Core P :=
  match c.fin with
  | some fin =>
    (none, { c with
      phase := .done fun j => simPairs (c.T.out f6.1) fin.D fin.ystar fin.u f6.2 j (σ j) })
  | none =>
    match c.b, c.ab with
    | some b, some ab =>
      match Receiver.output c.T (c.sc b ab).recv σ (some lab) (some f6) with
      | some o => (none, { c with phase := .done o })
      | none => (none, c)
    | _, _ => (none, c)

/-- The receiver's party input, as `receiverInput`. -/
def inputCore (x : BatchInput P) (c : Core P) : Option (OTOutput P.Output) × Core P :=
  match x with
  | .choose σ =>
    match c.σ with
    | none => (none, { c with σ := some σ })
    | some _ => (none, c)
  | .query => (outputOf c.phase, c)
  | .send _ => (none, c)

/-! ### Hash calls -/

variable (P) in
/-- The hash call of a classical activation. -/
inductive HCall : Type
  /-- No call. -/
  | idle
  /-- The extraction at the digest `t`. -/
  | extract (t : BitVec P.wb)
  /-- The read at the packet `p`. -/
  | read (p : P.Packet)

variable (P) in
/-- The answer of a hash call: the extracted packet and the read value (dummies where unused). -/
abbrev HAns : Type := Option P.Packet × BitVec P.wb

/-- Make the hash call. -/
def callH {V : Type} : HCall P → ProbOracleComp (HashPorts P V) (HAns P)
  | .idle => pure (none, 0)
  | .extract t => (fun e => (e, 0)) <$> callExtract t
  | .read p => (fun y => (none, y)) <$> callRead p

/-- The answer of `hashTable P` in state `Hb`. -/
def tableAns (Hb : P.BindTable) : HCall P → HAns P
  | .idle => (none, 0)
  | .extract _ => (none, 0)
  | .read p => (none, Hb p)

/-! ### The receiver's processing and the network port -/

/-- The hash call of the receiver processing `m`: the extraction at flight 3, the read at the
decision. -/
def recvCall (c : Core P) (m : Flight P) : HCall P :=
  match c.phase, m with
  | .wait2, .f2 h => .extract h
  | .wait4 _, .f4 f4 =>
    match c.σ with
    | some _ => .read f4.1
    | none => .idle
  | _, _ => .idle

/-- **The receiver processes `m`**, given the answer `a` of `recvCall c m`, as `receiverOn`. -/
noncomputable def recvStep [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)
    (kn : Knobs) (c : Core P) (m : Flight P) (a : HAns P) : ProbComp (NetR P × Core P) :=
  match c.phase, m with
  | .wait2, .f2 h => front3 c h a.1
  | .wait4 h, .f4 f4 =>
    match c.σ with
    | some σ => decision scfg kn c h f4 σ a.2
    | none => pure (none, c)
  | .wait6 lab, .f6 f6 =>
    match c.σ with
    | some σ => pure (flight6Core c lab σ f6)
    | none => pure (none, c)
  | _, _ => pure (none, c)

/-- The hash call of a classical network activation. -/
def netCall (c : Core P) : NetQ P → HCall P
  | .deliver i =>
    if i = 1 then
      match c.phase with
      | .start => .idle
      | _ =>
        match c.sOut with
        | some m => recvCall c m
        | none => .idle
    else .idle
  | .inject i m => if i = 0 then recvCall c m else .idle
  | _ => .idle

/-- **A classical network activation**, given the answer `a` of `netCall c q`, as `netStep {0}`:
`deliver 1` starts the receiver or has it process `sOut`; `inject 0 m` sets `sOut` and has the
receiver process `m`; `read i` returns a last flight; everything else is ignored. -/
noncomputable def netStepC [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)
    (kn : Knobs) (c : Core P) : NetQ P → HAns P → ProbComp (NetR P × Core P)
  | .deliver i, a =>
    if i = 1 then
      match c.phase with
      | .start => pure (front1 c)
      | _ =>
        match c.sOut with
        | some m => recvStep scfg kn c m a
        | none => pure (none, c)
    else pure (none, c)
  | .read i, _ => pure (if i = 0 then c.sOut else c.out, c)
  | .inject i m, a => if i = 0 then recvStep scfg kn { c with sOut := some m } m a else pure
      (none, c)
  | .ro _, _ => pure (none, c)

/-! ### The machine -/

variable (P) in
/-- The ports of the routed interface. -/
abbrev RIdx : Type := (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)

/-- A classical network activation, as a program of the machine: the hash call, then the sample. -/
noncomputable def netAct [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)
    (q : NetQ P) (c : Core P) {V : Type} :
    ProbOracleComp (HashPorts P V) (RoutedNetR (OTOutput P.Output) (NetR P) × Core P) := do
  let a ← callH (netCall c q)
  let r ← ProbOracleComp.sample (netStepC scfg kn c q a)
  return (.inr r.1, r.2)

/-- **The core handler** with the knobs `kn`: the party port, the adversary's party inputs
(ignored or refused), the two gates, and the classical network activations. -/
noncomputable def coreHandle [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)
    (kn : Knobs) : (q : RIdx P) →
      StateT (Core P) (ProbOracleComp (HashPorts P (Empty ⊕ RLend P q))) (RSpec P q)
  | .inl (i, x) => fun c => pure (if i = 0 then (none, c) else inputCore x c)
  | .inr (.inl _) => fun c => pure (.inl none, c)
  | .inr (.inr (.ro .mainQuery)) => fun c => do
    let _ ← ProbOracleComp.query
      (spec := HashPorts P (Empty ⊕ RLend P (.inr (.inr (.ro .mainQuery)))))
      (.inl (mainGateOp P c.T Function.Embedding.inr))
    return (.inr none, c)
  | .inr (.inr (.ro .bindQuery)) => fun c => do
    let _ ← callQuery (V := Empty ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
      Function.Embedding.inr
    return (.inr none, c)
  | .inr (.inr (.deliver i)) => fun c => netAct scfg kn (.deliver i) c
  | .inr (.inr (.read i)) => fun c => netAct scfg kn (.read i) c
  | .inr (.inr (.inject i m)) => fun c => netAct scfg kn (.inject i m) c

/-! ### The configurations of the chain -/

namespace HybCfg

/-- Hybrid 1: cells at time zero, no refresh, uniform opposite keys, eager coins, the honest back
end, no consistency requirement. -/
def h1 : HybCfg := ⟨.init, false, .uniform, false, false, .honest, false⟩

/-- Hybrid 2: the seed slice refreshed at flight 3. -/
def h2 : HybCfg := ⟨.init, true, .uniform, false, false, .honest, false⟩

/-- Hybrid 3: honest opposite keys. Also hybrid 4 (with `forget ExtractableOracle`). -/
def h3 : HybCfg := ⟨.init, true, .honest, false, false, .honest, false⟩

/-- Hybrid 5: the consistency requirement. -/
def h5 : HybCfg := ⟨.init, true, .honest, false, false, .honest, true⟩

/-- Hybrid 5 with lazy `v`, `b` and `ab` (step 6a). -/
def h5L : HybCfg := ⟨.init, true, .honest, true, true, .honest, true⟩

/-- Hybrid 6: the mixed back end. -/
def h6 : HybCfg := ⟨.init, true, .honest, true, true, .mixed, true⟩

/-- Hybrid 7: the `sim` back end. -/
def h7 : HybCfg := ⟨.init, true, .honest, true, true, .sim, true⟩

/-- Hybrid 8: no consistency requirement. Also hybrid 9 (with `hashTable`). -/
def h8 : HybCfg := ⟨.init, true, .honest, true, true, .sim, false⟩

/-- Hybrid 9 with eager `v` (step 9→10); `b` and `ab` stay lazy. -/
def h9E : HybCfg := ⟨.init, true, .honest, false, true, .sim, false⟩

/-- Hybrid 10: no refresh. -/
def h10 : HybCfg := ⟨.init, false, .honest, false, true, .sim, false⟩

/-- Hybrid 11: the cells programmed at the flight-1 activation. -/
def h11 : HybCfg := ⟨.boundary, false, .honest, false, true, .sim, false⟩

end HybCfg

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P)

/-- **The hybrid machine**: state `Knobs × Core P`; each activation runs `coreHandle` with the
knobs of the state, which it keeps. Its own `init` is that of hybrid 1; the hybrids replace it
(`SOuter`). -/
noncomputable def SOuter₀ (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) :
    QMachine Empty (HashLend P) (HashSpec P) (RLend P) (RSpec P) where
  State := OState P
  init := init₀ P keyS HybCfg.h1
  handle q := fun s => (fun x => (x.1, (s.1, x.2))) <$> (coreHandle scfg s.1 q).run s.2

/-- **The hybrid of configuration `cfg`.** -/
noncomputable def SOuter (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (cfg : HybCfg) :
    QMachine Empty (HashLend P) (HashSpec P) (RLend P) (RSpec P) :=
  { SOuter₀ P keyS scfg with init := init₀ P keyS cfg }

/-- **The core machine with fixed knobs** (a proof device): state `Core P`, the initial core of
`cfg`, and `coreHandle` with the knobs `kn`. `(SOuter cfg).comp H` runs as
`(SFix cfg.knobs cfg).comp H` (`SOuter_comp_run`). -/
noncomputable def SFix (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (kn : Knobs)
    (cfg : HybCfg) : QMachine Empty (HashLend P) (HashSpec P) (RLend P) (RSpec P) where
  State := Core P
  init := initCore P keyS cfg
  handle := coreHandle scfg kn

/-- The flat activations of `(SFix kn cfg).comp (hashTable P)`, on `Core P × P.BindTable`. -/
noncomputable def flatCore (scfg : SimConfig P) (kn : Knobs) : (q : RIdx P) →
    StateT (Core P × P.BindTable)
      (ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P q) (fun _ : Empty => Empty)
        OracleSpec.empty)) (RSpec P q)
  | .inl (i, x) => fun s =>
    pure ((if i = 0 then (none, s.1) else inputCore x s.1).1,
      ((if i = 0 then (none, s.1) else inputCore x s.1).2, s.2))
  | .inr (.inl _) => fun s => pure (.inl none, s)
  | .inr (.inr (.ro .mainQuery)) => fun s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
        (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl (mainGateOp P s.1.T Function.Embedding.inr))
    return (.inr none, s)
  | .inr (.inr (.ro .bindQuery)) => fun s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
        (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl (bindGateOp P s.2 Function.Embedding.inr))
    return (.inr none, s)
  | .inr (.inr (.deliver i)) => fun s =>
    (fun r => (.inr r.1, (r.2, s.2))) <$> ProbOracleComp.sample
      (netStepC scfg kn s.1 (.deliver i) (tableAns s.2 (netCall s.1 (.deliver i))))
  | .inr (.inr (.read i)) => fun s =>
    (fun r => (.inr r.1, (r.2, s.2))) <$> ProbOracleComp.sample
      (netStepC scfg kn s.1 (.read i) (tableAns s.2 (netCall s.1 (.read i))))
  | .inr (.inr (.inject i m)) => fun s =>
    (fun r => (.inr r.1, (r.2, s.2))) <$> ProbOracleComp.sample
      (netStepC scfg kn s.1 (.inject i m) (tableAns s.2 (netCall s.1 (.inject i m))))

/-- **The flat hybrid with the plain packet hash**: `(SFix kn cfg).comp (hashTable P)`, written
directly (`SFix_comp_eq`). -/
noncomputable def SFlat (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (kn : Knobs)
    (cfg : HybCfg) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := Core P × P.BindTable
  init := do
    let Hb ← ProbComp.uniform P.BindTable
    let c ← initCore P keyS cfg
    return (c, Hb)
  handle := flatCore P scfg kn

end Machine

/-! ### `SOuter` runs as `SFix` -/

section Fix

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- An activation of `SOuter₀` keeps the knobs and runs `coreHandle` on the core. -/
theorem SOuter₀_handle_run (q : RIdx P) (s : OState P) :
    ((SOuter₀ P keyS scfg).handle q).run s =
      (fun x => (x.1, (s.1, x.2))) <$> (coreHandle scfg s.1 q).run s.2 := rfl

/-- An activation of `SOuter cfg` is one of `SOuter₀`. -/
theorem SOuter_handle (cfg : HybCfg) : (SOuter P keyS scfg cfg).handle =
    (SOuter₀ P keyS scfg).handle :=
  rfl

variable {OH : Type} (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty (HashLend P)
    (HashSpec P))

/-- An activation of `(SOuter cfg).comp H` from the knobs `kn` is that of `(SFix kn cfg').comp H`,
with the knobs put back. -/
theorem SOuter_comp_handle (cfg cfg' : HybCfg) (kn : Knobs) (q : RIdx P) (c : Core P)
    (h : H.State) :
    (fun x => (x.1, ((kn, x.2.1), x.2.2))) <$> (((SFix P keyS scfg kn cfg').comp H).handle q).run
        (c, h) =
      (((SOuter P keyS scfg cfg).comp H).handle q).run ((kn, c), h) := by
  rw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below]
  change _ = Equiv.prodAssoc _ _ _ <$> (H.below Empty (Function.Embedding.refl _)).runFrom
    ((fun x => (x.1, (kn, x.2))) <$> (coreHandle scfg kn q).run c) h
  rw [Machine.runFrom_map, Functor.map_map, Functor.map_map]
  rfl

/-- **`SOuter cfg` runs as `SFix cfg.knobs cfg`**, in front of every closed packet-hash machine. -/
theorem SOuter_comp_run [Wires OH] (cfg : HybCfg) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {α : Type} (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SOuter P keyS scfg cfg).comp H).run Z ρ = ((SFix P keyS scfg cfg.knobs cfg).comp H).run Z ρ :=
  (QMachine.run_eq_of_map ((SFix P keyS scfg cfg.knobs cfg).comp H)
      ((SOuter P keyS scfg cfg).comp H)
    (fun s => ((cfg.knobs, s.1), s.2))
    (by
      simp only [QMachine.comp, SOuter, SFix, init₀, initCore, ProbComp.eval_bind,
          ProbComp.eval_pure,
        ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      congr 1
      funext a
      erw [ProbComp.eval_bind, ProbComp.eval_map]
      simp only [PMF.map, PMF.bind_bind, ProbComp.eval_pure]
      congr 1
      funext d
      exact PMF.pure_bind _ _)
    (fun q s => SOuter_comp_handle keyS scfg H cfg cfg cfg.knobs q s.1 s.2) Z ρ).symm

end Fix

/-! ### The closed form with the plain packet hash -/

section Flat

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.Table] in
/-- The hash calls, answered by `hashTable P` below a caller: `tableAns`. -/
theorem hashTable_runFrom_callH {OA L V : Type} (ρw : (OA ⊕ Empty) ⊕ L ↪ V) (Hb : P.BindTable)
    (call : HCall P) :
    ((hashTable P).below OA ρw).runFrom (callH call) Hb = pure (tableAns Hb call, Hb) := by
  cases call with
  | idle => rfl
  | extract t =>
    simp only [callH]
    rfl
  | read p =>
    simp only [callH]
    rfl

omit [Nonempty P.Seed] in
/-- A classical network activation, answered by `hashTable P` below a caller: the sample of
`netStepC` on `tableAns`. -/
theorem hashTable_runFrom_netAct (kn : Knobs) (q : NetQ P) (c : Core P) {OA L : Type}
    {V : Type} (ρw : (OA ⊕ Empty) ⊕ L ↪ V) (Hb : P.BindTable) :
    Equiv.prodAssoc _ _ _ <$> ((hashTable P).below OA ρw).runFrom (netAct (V := OA ⊕ L) scfg kn q c)
        Hb =
      (fun r => (Sum.inr r.1, (r.2, Hb))) <$>
        ProbOracleComp.sample (netStepC scfg kn c q (tableAns Hb (netCall c q))) := by
  unfold netAct
  erw [Machine.runFrom_bind, hashTable_runFrom_callH, pure_bind, Machine.runFrom_bind,
    Machine.runFrom_sample]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Machine.runFrom_pure]
  rfl

/-- The device wires of the outer activation, in a composition by itself. -/
private theorem inr_trans_compWires {L : Type} :
    (Function.Embedding.inr : L ↪ Empty ⊕ L).trans
        ((compWires (OA := Empty) (OP := Empty) (L := L)).trans (Function.Embedding.refl _)) =
      Function.Embedding.inr := by
  ext x
  rfl

/-- The lent wires of the inner activation, in a composition by itself. -/
private theorem inr_trans_innerWires {L : Type} :
    (Function.Embedding.inr : L ↪ Empty ⊕ L).trans
        (innerWires (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ L))
          (Function.Embedding.inr : L ↪ Empty ⊕ L)) =
      (Function.Embedding.inr : L ↪ (Empty ⊕ Empty) ⊕ L) := by
  ext x
  rfl

/-- **The closed form**: every activation of `(SFix kn cfg).comp (hashTable P)` is `flatCore`. -/
theorem SFix_comp_handle (kn : Knobs) (cfg : HybCfg) (q : RIdx P) (s : Core P × P.BindTable) :
    (((SFix P keyS scfg kn cfg).comp (hashTable P)).handle q).run s = (flatCore P scfg kn q).run s
        := by
  obtain ⟨c, Hb⟩ := s
  refine (QMachine.comp_handle_run_below _ _ _ _).trans ?_
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · simp only [SFix, coreHandle, StateT.run]
    rfl
  · simp only [SFix, coreHandle, StateT.run]
    rfl
  · rcases q with i | i | ⟨i, m⟩ | q
    · exact hashTable_runFrom_netAct scfg kn (.deliver i) c _ Hb
    · exact hashTable_runFrom_netAct scfg kn (.read i) c _ Hb
    · exact hashTable_runFrom_netAct scfg kn (.inject i m) c _ Hb
    · cases q
      · simp only [SFix, coreHandle, StateT.run, flatCore]
        rfl
      · simp only [SFix, coreHandle, StateT.run, flatCore]
        rfl

/-- **`(SFix kn cfg).comp (hashTable P)` is the flat machine `SFlat kn cfg`.** -/
theorem SFix_comp_eq (kn : Knobs) (cfg : HybCfg) :
    (SFix P keyS scfg kn cfg).comp (hashTable P) = SFlat P keyS scfg kn cfg := by
  change QMachine.mk _ _ _ = QMachine.mk _ _ _
  congr 1
  funext q s
  exact SFix_comp_handle keyS scfg kn cfg q s

/-- **`(SOuter cfg).comp (hashTable P)` runs as `SFlat cfg.knobs cfg`.** -/
theorem SOuter_comp_hashTable_run (cfg : HybCfg) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {α : Type} (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SOuter P keyS scfg cfg).comp (hashTable P)).run Z ρ = (SFlat P keyS scfg cfg.knobs cfg).run Z
        ρ := by
  rw [SOuter_comp_run, SFix_comp_eq]

end Flat

end QromOT.BatchOTq.Sender
