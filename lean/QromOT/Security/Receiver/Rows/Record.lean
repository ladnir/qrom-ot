module

public import QromOT.Security.Receiver.Bind.Worlds

/-!
# Step 4, the record: the tweak world that remembers flight 1 (exact)

The row steps (step 4) and the score step (step 4′) read the flight 1 that the sender acted on and
the difference `Δ` after flight 4. The bind worlds (`Bind.BState`) forget flight 1 at flight 4
(the phase `wait5` keeps only flight 4 and `Δ`) and forget `Δ` at flight 6 (`done`). The **row
worlds** have their own state `RState`, in which the phase keeps them:

| phase | holds |
|---|---|
| `wait1` | nothing |
| `wait3 f1` | flight 1 |
| `wait5 f1 f4 Δ` | flight 1, flight 4, and `Δ` (odd) |
| `done f1 Δ` | flight 1 and `Δ` |

So the record of flight 1 is write-once by construction: from the first effective flight 1 on
(the transition `wait1 → wait3 f1`), every phase carries that `f1`, and it is the flight 1 from
which the sender forms its packet at flight 4. `RPhase.f1?` reads it.

`RState` has no `pre` field: in the tweak world and all later worlds the adversary's packet-hash
gate is `Hb` (in `Bind.Wtw`, `pre = none` always).

## Main definitions

* `RState`, `RPhase`: the state of the row worlds.
* `rowWorld init send`: the closed machine with the routed interface and the (possibly sampling)
  sender step `send`, as `Bind.flatWorld`.
* `rSendWith act4`: a sender step that is honest outside flight 4 and runs `act4` at flight 4.
* `Wrec`: the tweak world with the record.

## Main results

* `Wtw_eq_Wrec`: the tweak world `Bind.Wtw` and `Wrec` give every program the same law
  (`QMachine.run_eq_of_map`, forgetting flight 1 and the oddness of `Δ`).
* `row_run_eq`: a kernel step between two row worlds whose kernel fills fields in (a copy of
  `Bind.flat_run_eq` for `RState`).
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Rows

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum QromOT.BatchOTq.Receiver.Bind

variable (P : Params)

/-- The sender's phase in the row worlds. After flight 1 every phase keeps flight 1; after
flight 4 every phase keeps `Δ`, odd. -/
inductive RPhase : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Received flight 1 `f1` and sent flight 2; expects flight 3. -/
  | wait3 (f1 : P.Flight1)
  /-- Sent flight 4 `f4` with the difference `Δ`, for flight 1 `f1`; expects flight 5. -/
  | wait5 (f1 : P.Flight1) (f4 : P.Flight4) (Δ : {Δ : P.L // P.π Δ = 1})
  /-- Sent flight 6, for flight 1 `f1`, with the difference `Δ`. -/
  | done (f1 : P.Flight1) (Δ : {Δ : P.L // P.π Δ = 1})

/-- The state of the row worlds: `Bind.BState` without `pre`, with the honest sender inlined and
the phase `RPhase`. -/
structure RState : Type where
  /-- The sender's coins. -/
  coins : SendCoins P
  /-- The sender's input, write-once. -/
  msgs : Option P.Pairs
  /-- The flight the sender expects next. -/
  phase : RPhase P
  /-- The sender's last outgoing flight. -/
  out : Option (Flight P)
  /-- The main table. -/
  T : P.Table
  /-- The packet hash: the honest digest's table, and the adversary's gate. -/
  Hb : P.BindTable
  /-- The digest coin, if the digest is not read from `Hb`. -/
  dig : Option (BitVec P.wb)
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

variable {P}

/-- The flight 1 the sender acted on, if any. -/
def RPhase.f1? : RPhase P → Option P.Flight1
  | .wait1 => none
  | .wait3 f1 => some f1
  | .wait5 f1 _ _ => some f1
  | .done f1 _ => some f1

/-- The digest of the packet `L`: the coin, or `Hb L`. -/
def RState.digest (s : RState P) (L : P.Packet) : BitVec P.wb := s.dig.getD (s.Hb L)

/-- The packet hash after flight 4 with packet `L`: programmed at `L` to the coin, if any. -/
def RState.prog (s : RState P) (L : P.Packet) : P.BindTable :=
  match s.dig with
  | none => s.Hb
  | some h => Function.update s.Hb L h

/-! ### The sender -/

/-- The reply to flight 1: the digest of the packet. -/
def rOnF1 (s : RState P) (f1 : P.Flight1) : NetR P × RState P :=
  let h := s.digest (Sender.packet s.T s.coins f1)
  (some (.f2 h), { s with phase := .wait3 f1, out := some (.f2 h) })

/-- **Flight 4**, with the coins `c` and the packet `L`: the tags and `Δ` are the honest ones for
`c`; the trigger programs the packet hash and clears the digest coin. -/
def rPost4 (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) (c : SendCoins P) (L : P.Packet) :
    NetR P × RState P :=
  let f4 : P.Flight4 := (L, Sender.tags s.T c ρ)
  (some (.f4 f4),
    { s with coins := c, phase := .wait5 f1 f4 ⟨Sender.delta s.T c ρ, tweak_odd c.Δ₀ s.T ρ⟩,
             out := some (.f4 f4), Hb := s.prog L, dig := none })

/-- Flight 6, as `senderOn`. -/
def rOnF5 (s : RState P) (f1 : P.Flight1) (f4 : P.Flight4) (Δ : {Δ : P.L // P.π Δ = 1})
    (f5 : P.Flight5) : NetR P × RState P :=
  match s.msgs with
  | some msgs =>
    match Sender.flight6 s.T s.coins msgs (some (f4, Δ.1)) (some f5) with
    | some f6 => (some (.f6 f6), { s with phase := .done f1 Δ, out := some (.f6 f6) })
    | none => (none, s)
  | none => (none, s)

/-- **A sender step of the row worlds**: honest outside flight 4; at flight 4 (phase `wait3 f1`,
flight 3 `ρ`) it runs `act4 s f1 ρ`. -/
def rSendWith (act4 : RState P → P.Flight1 → P.Seed → ProbComp (NetR P × RState P))
    (s : RState P) (m : Flight P) : ProbComp (NetR P × RState P) :=
  match s.phase, m with
  | .wait1, .f1 f1 => pure (rOnF1 s f1)
  | .wait3 f1, .f3 ρ => act4 s f1 ρ
  | .wait5 f1 f4 Δ, .f5 f5 => pure (rOnF5 s f1 f4 Δ f5)
  | _, _ => pure (none, s)

/-- The deterministic sender step with the flight-4 step `a4`. -/
def rSendC (a4 : RState P → P.Flight1 → P.Seed → NetR P × RState P) (s : RState P)
    (m : Flight P) : NetR P × RState P :=
  match s.phase, m with
  | .wait1, .f1 f1 => rOnF1 s f1
  | .wait3 f1, .f3 ρ => a4 s f1 ρ
  | .wait5 f1 f4 Δ, .f5 f5 => rOnF5 s f1 f4 Δ f5
  | _, _ => (none, s)

theorem rSendWith_pure (a4 : RState P → P.Flight1 → P.Seed → NetR P × RState P) (s : RState P)
    (m : Flight P) : rSendWith (fun s f1 ρ => pure (a4 s f1 ρ)) s m = pure (rSendC a4 s m) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> cases m <;> rfl

/-- Outside flight 4, two sender steps of the form `rSendWith` agree. -/
theorem rSendWith_eq (act₁ act₂ : RState P → P.Flight1 → P.Seed → ProbComp (NetR P × RState P))
    (s : RState P) (m : Flight P) (hm : ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ) :
    rSendWith act₁ s m = rSendWith act₂ s m := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait3 f1 =>
    cases m with
    | f3 ρ => exact absurd rfl (hm f1 ρ rfl)
    | _ => rfl
  | _ => cases m <;> rfl

/-- At flight 4, `rSendWith` is its flight-4 step. -/
theorem rSendWith_f4 (act4 : RState P → P.Flight1 → P.Seed → ProbComp (NetR P × RState P))
    (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) (hph : s.phase = .wait3 f1) :
    rSendWith act4 s (.f3 ρ) = act4 s f1 ρ := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  subst hph
  rfl

/-- A party input: the sender's input for party `0`, write-once; refused for party `1`. -/
def rInput (i : Fin 2) (x : BatchInput P) (s : RState P) : Option (OTOutput P.Output) × RState P :=
  if i = 0 then
    match x, s.msgs with
    | .send msgs, none => (none, { s with msgs := some msgs })
    | _, _ => (none, s)
  else (none, s)

/-- A classical network call, with a (possibly sampling) sender step `send`. -/
def rNetP (send : RState P → Flight P → ProbComp (NetR P × RState P)) :
    NetQ P → RState P → ProbComp (NetR P × RState P)
  | .deliver i, s =>
    if i = 0 then
      match s.rOut with
      | some m => send s m
      | none => pure (none, s)
    else pure (none, s)
  | .read i, s => pure (if i = 0 then s.out else s.rOut, s)
  | .inject i m, s => if i = 0 then pure (none, s) else send { s with rOut := some m } m
  | .ro _, s => pure (none, s)

/-- A network call of a row world: the classical calls are `rNetP`; the coherent ones apply the
gates of `T` and of `Hb`. -/
noncomputable def rNet (send : RState P → Flight P → ProbComp (NetR P × RState P)) :
    (q : NetQ P) → RState P →
      ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
        (RoutedNetR (OTOutput P.Output) (NetR P) × RState P)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P s.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P s.Hb Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s => (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample
      (rNetP send (.deliver i) s)
  | .read i, s => (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (rNetP send (.read i) s)
  | .inject i m, s =>
    (fun r => (.inr r.1, r.2)) <$> ProbOracleComp.sample (rNetP send (.inject i m) s)

variable (P)

/-- **A row world** with initial law `init` and sender step `send`. -/
noncomputable def rowWorld (init : ProbComp (RState P))
    (send : RState P → Flight P → ProbComp (NetR P × RState P)) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := RState P
  init := init
  handle
    | .inl (i, x) => fun s => pure (rInput i x s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => rNet send q s

/-! ### The tweak world with the record -/

variable {P}

/-- Flight 4 of the tweak world: the coins `coinsAt3 true` (`Δ₀ := Δ + Γ`) and the honest packet
for them. -/
def recF4 (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) : NetR P × RState P :=
  rPost4 s f1 ρ (coinsAt3 true s.T ρ s.coins) (Sender.packet s.T (coinsAt3 true s.T ρ s.coins) f1)

/-- The sender of `Wrec`: the tweak world's sender. -/
def recSend (s : RState P) (m : Flight P) : ProbComp (NetR P × RState P) :=
  rSendWith (fun s f1 ρ => pure (recF4 s f1 ρ)) s m

section Inits

variable (P) [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

/-- The initial law of the row worlds: `Bind.initOp`'s (`T`, `K`, the digest coin `h`, the
coins). -/
noncomputable def initR : ProbComp (RState P) := do
  let T ← ProbComp.uniform P.Table
  let K ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  let sc ← sendCoinsS P encS
  return ⟨sc, none, .wait1, none, T, K, some h, none⟩

/-- **The tweak world with the record**: `Bind.Wtw`, in which the sender's phase keeps flight 1
and `Δ`. -/
noncomputable def Wrec :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  rowWorld P (initR P encS) recSend

end Inits

/-! ### The activations of a row world -/

section Handle

variable (init : ProbComp (RState P)) (send : RState P → Flight P → ProbComp (NetR P × RState P))

theorem rowWorld_handle_inl (i : Fin 2) (x : BatchInput P) (s : RState P) :
    ((rowWorld P init send).handle (.inl (i, x))).run s = pure (rInput i x s) := rfl

theorem rowWorld_handle_routed (y : Fin 2 × BatchInput P) (s : RState P) :
    ((rowWorld P init send).handle (.inr (.inl y))).run s = pure (.inl none, s) := rfl

theorem rowWorld_handle_net (q : NetQ P) (s : RState P) :
    ((rowWorld P init send).handle (.inr (.inr q))).run s = rNet send q s := rfl

/-- The deterministic classical network calls. -/
def rNetC (a4 : RState P → P.Flight1 → P.Seed → NetR P × RState P) (q : NetQ P)
    (s : RState P) : NetR P × RState P :=
  match q with
  | .deliver i =>
    if i = 0 then
      match s.rOut with
      | some m => rSendC a4 s m
      | none => (none, s)
    else (none, s)
  | .read i => (if i = 0 then s.out else s.rOut, s)
  | .inject i m => if i = 0 then (none, s) else rSendC a4 { s with rOut := some m } m
  | .ro _ => (none, s)

theorem rNetP_pure (a4 : RState P → P.Flight1 → P.Seed → NetR P × RState P) (q : NetQ P)
    (s : RState P) :
    rNetP (rSendWith fun s f1 ρ => pure (a4 s f1 ρ)) q s = pure (rNetC a4 q s) := by
  rcases q with i | i | ⟨i, m⟩ | q
  · simp only [rNetP, rNetC]
    split_ifs
    · rcases s.rOut with _ | m
      · rfl
      · exact rSendWith_pure a4 s m
    · rfl
  · rfl
  · simp only [rNetP, rNetC]
    split_ifs
    · rfl
    · exact rSendWith_pure a4 _ m
  · rfl

end Handle

/-! ### `Wtw` is `Wrec` -/

section Record

/-- The bind phase of a row phase: forget flight 1 and the oddness of `Δ`. -/
def RPhase.toB : RPhase P → BPhase P
  | .wait1 => .wait1
  | .wait3 f1 => .wait3 f1
  | .wait5 _ f4 Δ => .wait5 (f4, Δ.1)
  | .done _ _ => .done

/-- The bind state of a row state. -/
def RState.toB (s : RState P) : BState P :=
  ⟨⟨s.coins, s.msgs, s.phase.toB, s.out⟩, s.T, s.Hb, none, s.dig, s.rOut⟩

theorem toB_input (i : Fin 2) (x : BatchInput P) (s : RState P) :
    bInput i x s.toB = ((rInput i x s).1, (rInput i x s).2.toB) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> rfl
  · simp [bInput, rInput, hi]

theorem toB_send (s : RState P) (m : Flight P) :
    bSendOn true s.toB m = ((rSendC recF4 s m).1, (rSendC recF4 s m).2.toB) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => cases m <;> rfl
  | wait3 f1 =>
    cases m with
    | f3 ρ => cases dig <;> rfl
    | _ => rfl
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6 <;>
          simp [bSendOn, rSendC, rOnF5, RState.toB, RPhase.toB, h6]
    | _ => rfl
  | done f1 Δ => cases m <;> rfl

theorem toB_net (q : NetQ P) (s : RState P) :
    netC true q s.toB = ((rNetC recF4 q s).1, (rNetC recF4 q s).2.toB) := by
  rcases q with i | i | ⟨i, m⟩ | q
  · simp only [netC, rNetC]
    split_ifs
    · change (match s.rOut with
        | some m => bSendOn true s.toB m
        | none => (none, s.toB)) = _
      rcases s.rOut with _ | m
      · rfl
      · exact toB_send s m
    · rfl
  · rfl
  · simp only [netC, rNetC]
    split_ifs
    · rfl
    · exact toB_send { s with rOut := some m } m
  · rfl

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

theorem initR_toB : (initOp P encS).eval = (initR P encS).eval.map RState.toB := by
  simp only [initOp, initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rfl

theorem Wrec_step (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P))
    (s : RState P) :
    (fun x => (x.1, RState.toB x.2)) <$> ((Wrec P encS).handle q).run s =
      ((Wtw P encS).handle q).run s.toB := by
  rcases q with ⟨i, x⟩ | y | q
  · change (fun x => (x.1, RState.toB x.2)) <$> pure (rInput i x s) = pure (bInput i x s.toB)
    rw [toB_input, map_pure]
  · change (fun x => (x.1, RState.toB x.2)) <$> pure (Sum.inl none, s) = pure (Sum.inl none, s.toB)
    rw [map_pure]
  · have hnet : ∀ q : NetQ P, (∀ c, q ≠ .ro c) →
        (fun x => (x.1, RState.toB x.2)) <$> ((Wrec P encS).handle (.inr (.inr q))).run s =
          ((Wtw P encS).handle (.inr (.inr q))).run s.toB := by
      intro q hq
      rw [bindWorld_handle_net _ true q hq, toB_net]
      have h : ((Wrec P encS).handle (.inr (.inr q))).run s =
          (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (rNetP recSend q s) := by
        rcases q with i | i | ⟨i, m⟩ | c
        · rfl
        · rfl
        · rfl
        · exact absurd rfl (hq c)
      rw [h, show rNetP recSend q s = pure (rNetC recF4 q s) from rNetP_pure recF4 q s,
        ProbOracleComp.sample_pure, map_pure]
      rfl
    rcases q with i | i | ⟨i, m⟩ | c
    · exact hnet _ (fun c h => by cases h)
    · exact hnet _ (fun c h => by cases h)
    · exact hnet _ (fun c h => by cases h)
    · rcases c with _ | _
      · change (fun x => (x.1, RState.toB x.2)) <$> rNet recSend (.ro .mainQuery) s =
          flatNet (fun s m => pure (bSendOn true s m)) (.ro .mainQuery) s.toB
        simp only [rNet, flatNet, map_bind, map_pure]
        rfl
      · change (fun x => (x.1, RState.toB x.2)) <$> rNet recSend (.ro .bindQuery) s =
          flatNet (fun s m => pure (bSendOn true s m)) (.ro .bindQuery) s.toB
        simp only [rNet, flatNet, map_bind, map_pure]
        rfl

variable (P) in
/-- **The record step** (exact): the tweak world and the tweak world with the record give every
program on the routed interface, from every state of its wires, the same law. -/
theorem Wtw_eq_Wrec (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wtw P encS).run Y ρ = (Wrec P encS).run Y ρ :=
  (QMachine.run_eq_of_map (Wrec P encS) (Wtw P encS) RState.toB (initR_toB encS)
    (Wrec_step encS) Y ρ).symm

end Record

end QromOT.BatchOTq.Receiver.Rows
