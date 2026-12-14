module

public import QromOT.Security.Receiver.World
public import QromOT.Security.Receiver.Statement
public import QromOT.Security.Receiver.Bind.Kernel

/-!
# The flat worlds of the bind steps (steps 1, 2a, 2 and 3 of the corrupt-receiver slice)

Every world here is a closed `QMachine` with `W₀`'s register `Empty ⊕ Empty` and its routed
interface (`RLend P`, `RSpec P`), written flat: one classical state `BState` holding the honest
sender with its coins, the tables, the corrupted receiver's last flight, and the switches of the
hybrids. The switches live in the **state** and are set by `init` (S2), so that the two sides of
an oracle step are one machine with two inits.

## The state `BState`

* `snd : BSnd P`: the honest sender. Its fields are those of `SState` (coins, input `msgs`,
  phase, last outgoing flight `out`), except that after flight 1 the phase keeps **flight 1
  itself** (`BPhase.wait3 f1`), not the packet: the packet `L = Sender.packet T coins f1` is
  recomputed where it is needed (the honest digest at flight 1, flight 4). Since `T` and the coins
  do not change, this is the same sender (`toW0`, `W₀_eq_W0b`), and it lets the later worlds draw
  coins that the packet depends on lazily (step 3), and lets step 4 read flight 1 from the state.
* `T : P.Table`: the main table; `mainQuery` applies its gate; it never changes.
* `Hb : P.BindTable`: the packet hash. The honest digest reads it, and after flight 4 it is the
  adversary's gate.
* `pre : Option P.BindTable`: the adversary's `bindQuery` gate **before flight 4**, if it is not
  `Hb` (`BState.gate = pre.getD Hb`). It is `some` in the shadow world (step 1, side B) and on
  side A of the opening step (step 2); `none` elsewhere.
* `dig : Option (BitVec P.wb)`: the digest coin of the opening worlds. With `some h` the sender
  answers flight 1 with `h` and programs `Hb` at the packet to `h` when it sends flight 4
  (`BState.prog`); with `none` it reads the digest `Hb L`, as in `W₀`.
* `rOut : Option (Flight P)`: the corrupted receiver's last injected flight, as in `W₀`.

**The trigger.** When the sender sends flight 4 (phase `wait3 f1` and flight 3), it sets
`Hb := prog L`, `pre := none` and `dig := none`. From then on every world has the same kind of
state, and the two sides of an oracle step are in equal states.

## The worlds

`flatWorld init send` is the machine with the classical sender step `send`, which may sample
(the lazy worlds). `bindWorld tw init` is the deterministic one, whose sender is `bSendOn tw`:

| world | `init` | `pre` | `dig` | sender |
|---|---|---|---|---|
| `W0b` | `init0` | `none` | `none` | honest |
| `Wsh` (shadow) | `initSh` | `(saltSlice η).piecewise V Hb` | `none` | honest |
| `WopA` (opening, side A) | `initOpA` | `(saltSlice η).piecewise U K` | `h` | honest |
| `Wop` (opening) | `initOp` | `none` | `h` | honest |
| `Wtw` (tweak) | `initOp` | `none` | `h` | tweak (`tw = true`) |

In the tweak world the coin `coins.Δ₀` holds the difference `Δ` (uniform odd). At flight 4 the
sender replaces it by `Δ₀ := Δ + Γ(T, ρ)` (`coinsAt3`) and goes on as the honest sender, so that
flight 4 encrypts `rᵢ + a (Δ + Γ)` and the tags and flight 6 use `Δ` (`bSendOn_tweak_f3`).

## Main results

* `bindWorld_handle_net`: a classical network call of a deterministic bind world is `pure`.
* `flat_run_eq`: a kernel step between two flat worlds whose kernel fills fields in, reduced to
  the sender step and the initial laws.

The steps are in the sibling modules: `Shadow` (`W₀_eq_W0b`, step 1), `Lazy` (step 2a), `Opening`
(step 2), `Tweak` (step 3) and `Chain` (the composed bound); `Family` holds the classical
activations on families over the salt and the energy bound shared by steps 1 and 2.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Bind

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The packets with salt `η`. -/
def saltSlice (η : P.Salt) : Finset P.Packet := Finset.univ.filter fun L => L.1 = η

/-- The sender's phase in the bind worlds: the flight it expects next. After flight 1 it keeps
flight 1 itself; the packet is recomputed from it. -/
inductive BPhase : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Received flight 1 `f1` and sent flight 2; expects flight 3. -/
  | wait3 (f1 : P.Flight1)
  /-- Sent flight 4, with `Δ`; expects flight 5. -/
  | wait5 (st : P.Flight4 × P.L)
  /-- Sent flight 6. -/
  | done

/-- The honest sender of the bind worlds: `SState` with the phase `BPhase`. -/
structure BSnd : Type where
  /-- Its coins. -/
  coins : SendCoins P
  /-- Its input, write-once. -/
  msgs : Option P.Pairs
  /-- The flight it expects next. -/
  phase : BPhase P
  /-- Its last outgoing flight. -/
  out : Option (Flight P)

/-- The state of the bind worlds (see the module docstring for each field). -/
structure BState : Type where
  /-- The honest sender, with its coins. -/
  snd : BSnd P
  /-- The main table. -/
  T : P.Table
  /-- The packet hash: the honest digest's table, and the adversary's gate after flight 4. -/
  Hb : P.BindTable
  /-- The adversary's packet-hash gate before flight 4, if it is not `Hb`. -/
  pre : Option P.BindTable
  /-- The digest coin, if the digest is not read from `Hb`. -/
  dig : Option (BitVec P.wb)
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

variable {P}

/-- The sender's initial state. -/
def BSnd.init (c : SendCoins P) : BSnd P := ⟨c, none, .wait1, none⟩

/-- The adversary's packet-hash gate. -/
def BState.gate (s : BState P) : P.BindTable := s.pre.getD s.Hb

/-- The digest of the packet `L`: the coin, or `Hb L`. -/
def BState.digest (s : BState P) (L : P.Packet) : BitVec P.wb := s.dig.getD (s.Hb L)

/-- The packet hash after flight 4 with packet `L`: programmed at `L` to the coin, if any. -/
def BState.prog (s : BState P) (L : P.Packet) : P.BindTable :=
  match s.dig with
  | none => s.Hb
  | some h => Function.update s.Hb L h

/-- `Δ + Γ` is odd for odd `Δ`, since the tweak is even (`Params.tweak_even`). -/
theorem tweak_odd (Δ : {Δ : P.L // P.π Δ = 1}) (T : P.Table) (ρ : P.Seed) :
    P.π (Δ.1 + T.gamma ρ) = 1 := by
  rw [map_add, Δ.2, Params.Table.gamma, P.tweak_even, add_zero]

/-- The coins with which the sender forms flight 4: its own in the honest worlds; in the tweak
world (`tw`) the coin `Δ₀` holds `Δ`, and is replaced by `Δ + Γ(T, ρ)`. -/
def coinsAt3 (tw : Bool) (T : P.Table) (ρ : P.Seed) (c : SendCoins P) : SendCoins P :=
  if tw then { c with Δ₀ := ⟨c.Δ₀.1 + T.gamma ρ, tweak_odd c.Δ₀ T ρ⟩ } else c

/-- **The sender of the bind worlds** processes the flight `m`. Flight 1: reply the digest of the
packet. Flight 3: send flight 4 (with the coins `coinsAt3 tw`), and fire the trigger: `Hb := prog
L`, `pre := none`, `dig := none`. Flight 5: as `senderOn`. Anything else is ignored. -/
def bSendOn (tw : Bool) (s : BState P) (m : Flight P) : NetR P × BState P :=
  match s.snd.phase, m with
  | .wait1, .f1 f1 =>
    let h := s.digest (Sender.packet s.T s.snd.coins f1)
    (some (.f2 h), { s with snd := { s.snd with phase := .wait3 f1, out := some (.f2 h) } })
  | .wait3 f1, .f3 ρ =>
    let c := coinsAt3 tw s.T ρ s.snd.coins
    let L := Sender.packet s.T c f1
    let f4 : P.Flight4 := (L, Sender.tags s.T c ρ)
    (some (.f4 f4),
      { s with snd := { s.snd with coins := c, phase := .wait5 (f4, Sender.delta s.T c ρ),
                                   out := some (.f4 f4) },
               Hb := s.prog L, pre := none, dig := none })
  | .wait5 st, .f5 f5 =>
    match s.snd.msgs with
    | some msgs =>
      match Sender.flight6 s.T s.snd.coins msgs (some st) (some f5) with
      | some f6 =>
        (some (.f6 f6), { s with snd := { s.snd with phase := .done, out := some (.f6 f6) } })
      | none => (none, s)
    | none => (none, s)
  | _, _ => (none, s)

/-- A party input: the sender's input for party `0` (`send msgs`, write-once); refused for
party `1` (`routeCorrupt`). -/
def bInput (i : Fin 2) (x : BatchInput P) (s : BState P) : Option (OTOutput P.Output) × BState P :=
  if i = 0 then
    match x, s.snd.msgs with
    | .send msgs, none => (none, { s with snd := { s.snd with msgs := some msgs } })
    | _, _ => (none, s)
  else (none, s)

/-- A classical network call, with a (possibly sampling) sender step `send`. -/
def netP (send : BState P → Flight P → ProbComp (NetR P × BState P)) :
    NetQ P → BState P → ProbComp (NetR P × BState P)
  | .deliver i, s =>
    if i = 0 then
      match s.rOut with
      | some m => send s m
      | none => pure (none, s)
    else pure (none, s)
  | .read i, s => pure (if i = 0 then s.snd.out else s.rOut, s)
  | .inject i m, s => if i = 0 then pure (none, s) else send { s with rOut := some m } m
  | .ro _, s => pure (none, s)

/-- A network call of a flat world: the classical calls are `netP`; the coherent ones apply the
gates of `T` and of `BState.gate`. -/
noncomputable def flatNet (send : BState P → Flight P → ProbComp (NetR P × BState P)) :
    (q : NetQ P) → BState P →
      ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
        (RoutedNetR (OTOutput P.Output) (NetR P) × BState P)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P s.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P s.gate Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s => (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netP send (.deliver i) s)
  | .read i, s => (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netP send (.read i) s)
  | .inject i m, s =>
    (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (netP send (.inject i m) s)

variable (P)

/-- **A flat world** with initial law `init` and sender step `send`. -/
noncomputable def flatWorld (init : ProbComp (BState P))
    (send : BState P → Flight P → ProbComp (NetR P × BState P)) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := BState P
  init := init
  handle
    | .inl (i, x) => fun s => pure (bInput i x s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => flatNet send q s

/-- **A deterministic bind world**: the sender is `bSendOn tw`. -/
noncomputable def bindWorld (tw : Bool) (init : ProbComp (BState P)) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  flatWorld P init fun s m => pure (bSendOn tw s m)

/-! ### The initial laws and the worlds -/

section Inits

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

/-- The initial law of `W0b`: `W₀`'s. -/
noncomputable def init0 : ProbComp (BState P) := do
  let T ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  let sc ← sendCoinsS P encS
  return ⟨BSnd.init sc, T, Hb, none, none, none⟩

/-- The initial law of the shadow world: an independent uniform `V`, and the adversary's gate
before flight 4 is `V` on the slice of the salt, `Hb` elsewhere. -/
noncomputable def initSh : ProbComp (BState P) := do
  let T ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  let V ← ProbComp.uniform P.BindTable
  let sc ← sendCoinsS P encS
  return ⟨BSnd.init sc, T, Hb, some ((saltSlice P sc.η).piecewise V Hb), none, none⟩

/-- The initial law of side A of the opening step: the packet hash `K`, the gate before flight 4 is
`U` on the slice of the salt and `K` elsewhere, and the digest is the coin `h`. -/
noncomputable def initOpA : ProbComp (BState P) := do
  let T ← ProbComp.uniform P.Table
  let K ← ProbComp.uniform P.BindTable
  let U ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  let sc ← sendCoinsS P encS
  return ⟨BSnd.init sc, T, K, some ((saltSlice P sc.η).piecewise U K), some h, none⟩

/-- The initial law of the opening world: the packet hash `K` and the digest coin `h`. -/
noncomputable def initOp : ProbComp (BState P) := do
  let T ← ProbComp.uniform P.Table
  let K ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  let sc ← sendCoinsS P encS
  return ⟨BSnd.init sc, T, K, none, some h, none⟩

/-- `W₀` written as a bind world. -/
noncomputable abbrev W0b := bindWorld P false (init0 P encS)

/-- **The shadow world**: before flight 4 the adversary's packet-hash gate is
`(saltSlice η).piecewise V Hb`, with `V` independent and uniform; the digest is read from `Hb`;
from flight 4 on the gate is `Hb`. -/
noncomputable abbrev Wsh := bindWorld P false (initSh P encS)

/-- **Side A of the opening step**: before flight 4 the gate is `(saltSlice η).piecewise U K`; the
digest is the uniform coin `h`; at flight 4 the packet hash becomes `update K L h`. -/
noncomputable abbrev WopA := bindWorld P false (initOpA P encS)

/-- **The opening world**: the gate is `K` before flight 4 and `update K L h` from flight 4 on;
the digest is the uniform coin `h`. -/
noncomputable abbrev Wop := bindWorld P false (initOp P encS)

/-- **The tweak world**: the opening world in which the coin `Δ₀` holds `Δ`, and flight 4 uses
`Δ₀ := Δ + Γ`. -/
noncomputable abbrev Wtw := bindWorld P true (initOp P encS)

end Inits

variable {P}

/-! ### The activations -/

section Handle

variable (init : ProbComp (BState P)) (send : BState P → Flight P → ProbComp (NetR P × BState P))

theorem flatWorld_handle_inl (i : Fin 2) (x : BatchInput P) (s : BState P) :
    ((flatWorld P init send).handle (.inl (i, x))).run s = pure (bInput i x s) := rfl

theorem flatWorld_handle_routed (y : Fin 2 × BatchInput P) (s : BState P) :
    ((flatWorld P init send).handle (.inr (.inl y))).run s = pure (.inl none, s) := rfl

theorem flatWorld_handle_net (q : NetQ P) (s : BState P) :
    ((flatWorld P init send).handle (.inr (.inr q))).run s = flatNet send q s := rfl

/-- The classical network calls of `bindWorld`, deterministic. -/
def netC (tw : Bool) (q : NetQ P) (s : BState P) : NetR P × BState P :=
  match q with
  | .deliver i =>
    if i = 0 then
      match s.rOut with
      | some m => bSendOn tw s m
      | none => (none, s)
    else (none, s)
  | .read i => (if i = 0 then s.snd.out else s.rOut, s)
  | .inject i m => if i = 0 then (none, s) else bSendOn tw { s with rOut := some m } m
  | .ro _ => (none, s)

theorem netP_pure (tw : Bool) (q : NetQ P) (s : BState P) :
    netP (fun s m => pure (bSendOn tw s m)) q s = pure (netC tw q s) := by
  rcases q with i | i | ⟨i, m⟩ | q
  · simp only [netP, netC]
    split_ifs
    · cases s.rOut <;> rfl
    · rfl
  · rfl
  · simp only [netP, netC]
    split_ifs <;> rfl
  · rfl

/-- **A classical network call of a deterministic bind world** is `pure` of `netC`. -/
theorem bindWorld_handle_net (tw : Bool) (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : BState P) :
    ((bindWorld P tw init).handle (.inr (.inr q))).run s =
      pure (.inr (netC tw q s).1, (netC tw q s).2) := by
  rcases q with i | i | ⟨i, m⟩ | c
  · change (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netP _ _ s) = _
    rw [netP_pure]
    rfl
  · change (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netP _ _ s) = _
    rw [netP_pure]
    rfl
  · change (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netP _ _ s) = _
    rw [netP_pure]
    rfl
  · exact absurd rfl (hq c)

end Handle

/-! ### Kernel steps between flat worlds -/

section FlatKernel

variable {Z : Type} (send₁ send₂ : BState P → Flight P → ProbComp (NetR P × BState P))
  (Inv : BState P → Prop) (ν : PMF Z) (fill : BState P → Z → BState P)

/-- A classical call that changes nothing on both sides. -/
theorem noop_fill (s : BState P) {ρ : Type} (r : ρ) :
    (ν.bind fun z => (pure (r, fill s z) : ProbComp (ρ × BState P)).eval) =
      (pure (r, s) : ProbComp (ρ × BState P)).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z) :=
          by
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- The classical network calls, from the sender step. -/
theorem netP_fill
    (hrOut : ∀ s z, (fill s z).rOut = s.rOut) (hout : ∀ s z, (fill s z).snd.out = s.snd.out)
    (hset : ∀ s z r, fill { s with rOut := r } z = { fill s z with rOut := r })
    (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hsend : ∀ s m, Inv s → (ν.bind fun z => (send₁ (fill s z) m).eval) =
      (send₂ s m).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z))
    (q : NetQ P) (s : BState P) (hs : Inv s) :
    (ν.bind fun z => (netP send₁ q (fill s z)).eval) =
      (netP send₂ q s).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z) := by
  rcases q with i | i | ⟨i, m⟩ | c
  · simp only [netP]
    split_ifs
    · rcases hr : s.rOut with _ | m
      · simp only [hrOut, hr]
        exact noop_fill ν fill s none
      · simp only [hrOut, hr]
        exact hsend s m hs
    · exact noop_fill ν fill s none
  · simp only [netP, hout, hrOut]
    exact noop_fill ν fill s _
  · simp only [netP]
    split_ifs
    · exact noop_fill ν fill s none
    · simp only [← hset]
      exact hsend _ m (hsetInv s _ hs)
  · exact noop_fill ν fill s none

/-- The invariant is kept by the classical network calls. -/
theorem netP_keep (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hkeep : ∀ s m, Inv s → ∀ x ∈ (send₂ s m).eval.support, Inv x.2)
    (q : NetQ P) (s : BState P) (hs : Inv s) :
    ∀ x ∈ (netP send₂ q s).eval.support, Inv x.2 := by
  rcases q with i | i | ⟨i, m⟩ | c
  · simp only [netP]
    split_ifs
    · rcases hr : s.rOut with _ | m
      · simp [hs]
      · exact hkeep s m hs
    · simp [hs]
  · simp [netP, hs]
  · simp only [netP]
    split_ifs
    · simp [hs]
    · exact hkeep _ m (hsetInv s _ hs)
  · simp [netP, hs]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **A kernel step between two flat worlds** whose kernel draws `z ∼ ν` and fills it into the
state (`fill`), leaving the corrupted receiver's flight, the sender's last flight, the main table
and (under `Inv`) the packet-hash gate alone. It reduces to the sender steps (`hsend`), the party
inputs (`hin`) and the initial laws (`hinit`). -/
theorem flat_run_eq {WZ : Type} [Wires WZ] (init₁ init₂ : ProbComp (BState P))
    (hrOut : ∀ s z, (fill s z).rOut = s.rOut) (hout : ∀ s z, (fill s z).snd.out = s.snd.out)
    (hset : ∀ s z r, fill { s with rOut := r } z = { fill s z with rOut := r })
    (hT : ∀ s z, (fill s z).T = s.T) (hgate : ∀ s z, Inv s → (fill s z).gate = s.gate)
    (hin : ∀ i x s z, Inv s → bInput i x (fill s z) = ((bInput i x s).1, fill (bInput i x s).2 z))
    (hinInv : ∀ i x s, Inv s → Inv (bInput i x s).2)
    (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hsend : ∀ s m, Inv s → (ν.bind fun z => (send₁ (fill s z) m).eval) =
      (send₂ s m).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z))
    (hkeep : ∀ s m, Inv s → ∀ x ∈ (send₂ s m).eval.support, Inv x.2)
    (hinit : init₁.eval = init₂.eval.bind fun s => ν.map (fill s))
    (hinitInv : ∀ s ∈ init₂.eval.support, Inv s)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (flatWorld P init₁ send₁).run Y ρ = (flatWorld P init₂ send₂).run Y ρ := by
  refine QMachine.run_eq_of_kernel (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) Inv
    (fun s => ν.map (fill s)) (fun q s hs => ?step) (fun q s hs => ?keep) hinit hinitInv Y ρ
  case step =>
    have h : KStep (flatWorld P init₁ send₁) (flatWorld P init₂ send₂)
        (fun s => ν.map (fill s)) q s := by
      rcases q with ⟨i, x⟩ | y | q
      · refine kstep_sample (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill (.inl (i, x))
          s id (fun s₁ => pure (bInput i x s₁))
          (pure (bInput i x s)) (fun _ => rfl) rfl ?_
        simp only [hin i x s _ hs]
        exact noop_fill ν fill (bInput i x s).2 (bInput i x s).1
      · refine kstep_sample (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
          (.inr (.inl y)) s id (fun s₁ => pure (Sum.inl none, s₁))
          (pure (Sum.inl none, s)) (fun _ => rfl) rfl ?_
        exact noop_fill ν fill s _
      · rcases q with i | i | ⟨i, m⟩ | c
        · exact kstep_sample (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
            (.inr (.inr (.deliver i))) s Sum.inr
            (netP send₁ (.deliver i)) (netP send₂ (.deliver i) s) (fun _ => rfl) rfl
            (netP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · exact kstep_sample (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
            (.inr (.inr (.read i))) s Sum.inr
            (netP send₁ (.read i)) (netP send₂ (.read i) s) (fun _ => rfl) rfl
            (netP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · exact kstep_sample (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
            (.inr (.inr (.inject i m))) s Sum.inr
            (netP send₁ (.inject i m)) (netP send₂ (.inject i m) s) (fun _ => rfl) rfl
            (netP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · rcases c with _ | _
          · refine kstep_query (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
              (.inr (.inr (.ro .mainQuery))) s
              (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) (fun z => ?_) rfl
            change flatNet send₁ (.ro .mainQuery) (fill s z) = _
            simp only [flatNet]
            rw [hT s z]
            rfl
          · refine kstep_query (flatWorld P init₁ send₁) (flatWorld P init₂ send₂) ν fill
              (.inr (.inr (.ro .bindQuery))) s
              (bindGateOp P s.gate Function.Embedding.inr) (Sum.inr none) (fun z => ?_) rfl
            change flatNet send₁ (.ro .bindQuery) (fill s z) = _
            simp only [flatNet]
            rw [hgate s z hs]
            rfl
    intro τ oracle t
    refine (h oracle t).trans ?_
    congr 1
  case keep =>
    change KKeep (flatWorld P init₂ send₂) Inv q s
    rcases q with ⟨i, x⟩ | y | q
    · exact keep_pure (flatWorld P init₂ send₂) Inv (.inl (i, x)) s (bInput i x s).1
        (bInput i x s).2 rfl (hinInv i x s hs)
    · exact keep_pure (flatWorld P init₂ send₂) Inv (.inr (.inl y)) s (Sum.inl none) s rfl hs
    · rcases q with i | i | ⟨i, m⟩ | c
      · refine keep_sample (flatWorld P init₂ send₂) Inv (.inr (.inr (.deliver i))) s Sum.inr
          (netP send₂ (.deliver i) s) rfl ?_
        exact netP_keep send₂ Inv hsetInv hkeep _ s hs
      · refine keep_sample (flatWorld P init₂ send₂) Inv (.inr (.inr (.read i))) s Sum.inr
          (netP send₂ (.read i) s) rfl ?_
        exact netP_keep send₂ Inv hsetInv hkeep _ s hs
      · refine keep_sample (flatWorld P init₂ send₂) Inv (.inr (.inr (.inject i m))) s Sum.inr
          (netP send₂ (.inject i m) s) rfl ?_
        exact netP_keep send₂ Inv hsetInv hkeep _ s hs
      · rcases c with _ | _
        · exact keep_query (flatWorld P init₂ send₂) Inv (.inr (.inr (.ro .mainQuery))) s
            (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) rfl hs
        · exact keep_query (flatWorld P init₂ send₂) Inv (.inr (.inr (.ro .bindQuery))) s
            (bindGateOp P s.gate Function.Embedding.inr) (Sum.inr none) rfl hs

end FlatKernel

end QromOT.BatchOTq.Receiver.Bind
