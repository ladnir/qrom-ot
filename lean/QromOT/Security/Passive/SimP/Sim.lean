module

public import QromOT.Security.Passive.Outer
public import QromOT.Security.Sender.SimS.Sim

/-!
# The simulator `simP` of the passive case

`simP P encS H : Simulator P Empty` sits between the adversary and the corruption-routed `fbatchOT`
when no party is corrupted (`C = ∅`). It exports the routed network port of `batchOT` and imports
the routed network port of `fbatchOT` (whose party inputs it never uses: both parties are honest)
and the backdoor. It plays both honest parties without their inputs, as the final hybrid
`POuter … PCfg.h6` does (`Passive/Outer.lean`): no programmed cells, zero labels, every tail
hidden, tags from the uniform `W`, the correction and the flight-6 pads drawn lazily.

## State

* `View`: the honest content of flights 1–4, computed at `init` from the simulator's own coins:
  its own main table `T` and packet hash `Hb` (its emulation of the random oracle), flight 1
  `firstFlight n`, the packet `L` with zero labels and both tails of every row replaced, its digest
  `Hb L`, the check seed `ρ`, the tags (`hiddenTags`: the zero-column tags read from `T`, the rest
  from the uniform `W`), the output-map seed `ab` and the output salt `ζ`.
* `u`: flight 5's second component, drawn when the simulated receiver sends flight 5.
* `y`: the second component of the flight 5 that the simulated sender answered, and the flight-6
  values `Y`, drawn when the simulated sender sends flight 6.
* Both parties' phases (`RPhS`, `SPh`) and last outgoing flights.

The simulator draws only `T₀`, `Hb`, `n`, `ρ`, `ab`, the sender's coins, the tails and `W`; it
draws no receiver coin (`b`, key coins), no uniform key, no correction and no pad.

## Behaviour

* **Coherent ports.** `ro mainQuery` applies the XOR gate of `mainFun P T`, `ro bindQuery` that of
  `bindFun P Hb`.
* **Party-port calls of the adversary** are answered `.inl none` (audit N3): `routeCorrupt ∅`
  refuses them for honest parties. `inject` is answered `none` and ignored.
* **Flights 1–4** are released at the `deliver`s at which `π` releases them (`Outer.lean`'s table).
* **Flight 5.** When the simulated receiver would answer flight 4, it asks the backdoor `query` for
  the status; if the receiver has not given its input (`receiverReady = false`) it stalls, as the
  real receiver does. Otherwise it sends `(ab, u)` with a uniform `u`.
* **Flight 6.** When the simulated sender would answer flight 5, it asks the status; if the sender
  has not given its input (`senderReady = false`) it stalls. Otherwise it sends `(ζ, Y)` with a
  uniform `Y`.
* **Output.** When the simulated receiver would process flight 6, it calls the backdoor `deliver`.
  No `abort` is ever called.

## Main definitions

* `RPhS`, `View`, `View.toEager`, `SimSt`, `viewOf`, `recvF5`, `sendF6`, `sendDecide`,
  `recvDecide`, `recvOutput`, `simSend`, `simRecv`, `simNet`, `simInit`, `simP`.

## Main results

* `simP_isBounded`: if `encS` makes at most `c` calls, every activation of `simP` and its initial
  sampler make at most `Fintype.card P.Row * c + 13` calls.

Step 7, `Passive/SimP/Ideal.lean`, proves that the ideal execution with `simP` is the adversary in
front of `POuter … PCfg.h6`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.SimP

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs Cslib
  Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open QromOT.BatchOTq.Receiver.Sim (FQ FRep FLend FSpec callF ready)
open QromOT.BatchOTq.Sender.SimS (recvReady)

variable {P : Params}

/-! ### The state -/

/-- The simulated receiver's phase: no output (the output is `fbatchOT`'s) and no abort. -/
inductive RPhS : Type
  /-- Has not sent flight 1. -/
  | start
  /-- Sent flight 1. -/
  | wait2
  /-- Sent flight 3. -/
  | wait4
  /-- Sent flight 5. -/
  | wait6
  /-- Received flight 6 (and called the backdoor `deliver`). -/
  | done

variable (P) in
/-- **The honest content of flights 1–4**, computed at `init`. -/
structure View : Type where
  /-- The simulator's main table. -/
  T : P.Table
  /-- The simulator's packet hash. -/
  Hb : P.BindTable
  /-- Flight 1. -/
  f1 : P.Flight1
  /-- The packet. -/
  L : P.Packet
  /-- Flight 2, the digest. -/
  h : P.Flight2
  /-- Flight 3, the check seed. -/
  ρ : P.Seed
  /-- The tags. -/
  tg : P.Check → ZMod 2 → ZMod 2
  /-- The output-map seed. -/
  ab : P.OutSeed
  /-- The output salt. -/
  ζ : P.OutSalt

/-- The eager content of the final hybrid for a view: it accepts, and its output is
`select msgs σ`. -/
def View.toEager (v : View P) : Eager P :=
  ⟨v.T, v.Hb, v.f1, v.L, v.h, v.ρ, v.tg, true, v.ab, v.ζ, none⟩

variable (P) in
/-- **The simulator's state.** -/
structure SimSt : Type where
  /-- The honest content of flights 1–4. -/
  v : View P
  /-- Flight 5's second component, once sent. -/
  u : Option (Fin P.n → ZMod 2)
  /-- The second component of the flight 5 that the sender answered, and flight 6's values, once
  sent. -/
  y : Option ((Fin P.n → ZMod 2) × (Fin P.n → ZMod 2 → P.M))
  /-- The simulated receiver's phase. -/
  rph : RPhS
  /-- The simulated sender's phase. -/
  sph : SPh
  /-- The simulated receiver's last outgoing flight. -/
  rout : Option (Flight P)
  /-- The simulated sender's last outgoing flight. -/
  sout : Option (Flight P)

/-- The start state on the view `v`. -/
def SimSt.start (v : View P) : SimSt P := ⟨v, none, none, .start, .wait1, none, none⟩

/-- **The view from the coins**: the unprogrammed table `T₀`, flight 1 from the nonce, the packet
with zero labels and both tails of every row replaced, its digest, the hidden tags. -/
def viewOf (H : RowHiding P) (T₀ : P.Table) (Hb : P.BindTable) (n : FirstNonce P) (ρ : P.Seed)
    (ab : P.OutSeed) (sc : SendCoins P) (tl : P.Row → ZMod 2 → H.Tail)
    (W : P.Check → ZMod 2 → ZMod 2) : View P :=
  ⟨T₀, Hb, firstFlight n,
    tailPacket H Finset.univ T₀ sc (firstFlight n) (fun _ _ => 0) tl,
    Hb (tailPacket H Finset.univ T₀ sc (firstFlight n) (fun _ _ => 0) tl), ρ,
    hiddenTags (T₀.checkExp ρ) (fun j => T₀.bit sc.η ρ j 0 0) W, ab, sc.ζ⟩

/-! ### The steps -/

/-- **Flight 5**: a uniform `u`, sent as `(ab, u)`. -/
noncomputable def recvF5 (s : SimSt P) : ProbComp (NetR P × SimSt P) := do
  let u ← ProbComp.uniform (Fin P.n → ZMod 2)
  return (some (.f5 (s.v.ab, u)),
    { s with u := some u, rph := .wait6, rout := some (.f5 (s.v.ab, u)) })

/-- **Flight 6**, answering a flight 5 with second component `u'`: uniform values `Y`, sent as
`(ζ, Y)`. -/
noncomputable def sendF6 (s : SimSt P) (u' : Fin P.n → ZMod 2) : ProbComp (NetR P × SimSt P) := do
  let Y ← ProbComp.uniform (Fin P.n → ZMod 2 → P.M)
  return (some (.f6 (s.v.ζ, Y)),
    { s with y := some (u', Y), sph := .done, sout := some (.f6 (s.v.ζ, Y)) })

/-- **Flight 6 against `fbatchOT`**: ask the backdoor for the status; stall if the sender has not
given its input, else flight 6 (`sendF6`). -/
noncomputable def sendDecide {V : Type} (s : SimSt P) (u' : Fin P.n → ZMod 2) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimSt P) := do
  let st ← callF (.inr .query)
  if ready st then ProbOracleComp.sample (sendF6 s u') else return (none, s)

/-- **Flight 5 against `fbatchOT`**: ask the backdoor for the status; stall if the receiver has
not given its input, else flight 5 (`recvF5`). -/
noncomputable def recvDecide {V : Type} (s : SimSt P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimSt P) := do
  let st ← callF (.inr .query)
  if recvReady st then ProbOracleComp.sample (recvF5 s) else return (none, s)

/-- **The output**: the backdoor `deliver`, and the phase `done`. -/
def recvOutput {V : Type} (s : SimSt P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimSt P) := do
  let _ ← callF (.inr .deliver)
  return (none, { s with rph := .done })

/-- **The simulated sender** processes the flight `m`: flight 2 on a flight 1, flight 4 on a
flight 3, and on a flight 5, once `fbatchOT` reports the sender's input, flight 6. -/
noncomputable def simSend {V : Type} (s : SimSt P) (m : Flight P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimSt P) :=
  match s.sph, m with
  | .wait1, .f1 _ => pure (some (.f2 s.v.h), { s with sph := .wait3, sout := some (.f2 s.v.h) })
  | .wait3, .f3 _ =>
    pure (some (.f4 (s.v.L, s.v.tg)),
      { s with sph := .wait5, sout := some (.f4 (s.v.L, s.v.tg)) })
  | .wait5, .f5 f5 => sendDecide s f5.2
  | _, _ => pure (none, s)

/-- **The simulated receiver** processes the flight `m`: flight 3 on a flight 2; on a flight 4,
once `fbatchOT` reports the receiver's input, flight 5; on a flight 6, the backdoor `deliver`. -/
noncomputable def simRecv {V : Type} (s : SimSt P) (m : Flight P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimSt P) :=
  match s.rph, m with
  | .wait2, .f2 _ => pure (some (.f3 s.v.ρ), { s with rph := .wait4, rout := some (.f3 s.v.ρ) })
  | .wait4, .f4 _ => recvDecide s
  | .wait6, .f6 _ => recvOutput s
  | _, _ => pure (none, s)

/-- A network call of the simulator, as `netStep ∅`: `deliver 0` has the simulated sender process
the receiver's last flight; `deliver 1` starts the simulated receiver or has it process the
sender's last flight; `read i` returns party `i`'s last flight; `inject` is ignored; the coherent
ports apply the gates of the simulator's own tables. -/
noncomputable def simNet : (q : NetQ P) → SimSt P →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P)
  | .deliver i, s =>
    if i = 0 then
      match s.rout with
      | some m => Prod.map .inr id <$> simSend s m
      | none => pure (.inr none, s)
    else
      match s.rph with
      | .start =>
        pure (.inr (some (.f1 s.v.f1)), { s with rph := .wait2, rout := some (.f1 s.v.f1) })
      | _ =>
        match s.sout with
        | some m => Prod.map .inr id <$> simRecv s m
        | none => pure (.inr none, s)
  | .read i, s => pure (.inr (if i = 0 then s.sout else s.rout), s)
  | .inject _ _, s => pure (.inr none, s)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .mainQuery)) (FLend P) (FSpec P))
      (.inl (mainGateOp P s.v.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .bindQuery)) (FLend P) (FSpec P))
      (.inl (bindGateOp P s.v.Hb Function.Embedding.inr))
    return (.inr none, s)

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- **The simulator's coins**, in the order of `drawAll`: the main table, the packet hash, the
flight-1 nonce, the check seed, the output-map seed, the sender's coins, the tails, the tag bits.
-/
noncomputable def simInit (encS : ProbComp P.EncCoins) (H : RowHiding P) : ProbComp (SimSt P) := do
  let T₀ ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  let n ← ProbComp.uniform (FirstNonce P)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  let sc ← sendCoinsS P encS
  let tl ← ProbComp.uniform (P.Row → ZMod 2 → H.Tail)
  let W ← ProbComp.uniform (P.Check → ZMod 2 → ZMod 2)
  return SimSt.start (viewOf H T₀ Hb n ρ ab sc tl W)

variable (P) in
/-- **The simulator** of the passive case. -/
noncomputable def simP (encS : ProbComp P.EncCoins) (H : RowHiding P) : Simulator P Empty where
  State := SimSt P
  init := simInit P encS H
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr q => fun s => simNet q s

end Machine

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

/-- Flight 5 draws one coin. -/
theorem recvF5_isQueryBounded (s : SimSt P) : IsQueryBounded (recvF5 s) 1 :=
  (uniform_isQueryBounded _).bind (m := 0) fun _ => .pure _ _

/-- Flight 6 draws one coin. -/
theorem sendF6_isQueryBounded (s : SimSt P) (u' : Fin P.n → ZMod 2) :
    IsQueryBounded (sendF6 s u') 1 :=
  (uniform_isQueryBounded _).bind (m := 0) fun _ => .pure _ _

/-- Flight 6 against `fbatchOT` makes at most two calls. -/
theorem sendDecide_isQueryBounded {V : Type} (s : SimSt P) (u' : Fin P.n → ZMod 2) :
    IsQueryBounded (sendDecide (V := V) s u') 2 := by
  refine (IsCostBounded.query _).bind (m := 1) fun st => ?_
  split
  · exact isQueryBounded_sample (sendF6_isQueryBounded _ _)
  · exact .pure _ _

/-- Flight 5 against `fbatchOT` makes at most two calls. -/
theorem recvDecide_isQueryBounded {V : Type} (s : SimSt P) :
    IsQueryBounded (recvDecide (V := V) s) 2 := by
  refine (IsCostBounded.query _).bind (m := 1) fun st => ?_
  split
  · exact isQueryBounded_sample (recvF5_isQueryBounded _)
  · exact .pure _ _

/-- The output makes one call. -/
theorem recvOutput_isQueryBounded {V : Type} (s : SimSt P) :
    IsQueryBounded (recvOutput (V := V) s) 1 :=
  (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

/-- A simulated sender step makes at most two calls. -/
theorem simSend_isQueryBounded {V : Type} (s : SimSt P) (m : Flight P) :
    IsQueryBounded (simSend (V := V) s m) 2 := by
  unfold simSend
  split
  · exact .pure _ _
  · exact .pure _ _
  · exact sendDecide_isQueryBounded _ _
  · exact .pure _ _

/-- A simulated receiver step makes at most two calls. -/
theorem simRecv_isQueryBounded {V : Type} (s : SimSt P) (m : Flight P) :
    IsQueryBounded (simRecv (V := V) s m) 2 := by
  unfold simRecv
  split
  · exact .pure _ _
  · exact recvDecide_isQueryBounded _
  · exact (recvOutput_isQueryBounded _).mono (by omega)
  · exact .pure _ _

/-- A network call of the simulator makes at most two calls. -/
theorem simNet_isQueryBounded (q : NetQ P) (s : SimSt P) : IsQueryBounded (simNet q s) 2 := by
  cases q with
  | deliver i =>
    simp only [simNet]
    split
    · split
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simSend_isQueryBounded _ _)
      · exact .pure _ _
    · split
      · exact .pure _ _
      · split
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simRecv_isQueryBounded _ _)
        · exact .pure _ _
  | read i => exact .pure _ _
  | inject i m => exact .pure _ _
  | ro c =>
    cases c <;> exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- **The simulator's budget**: if `encS` makes at most `c` calls, every activation of `simP` and
its initial sampler make at most `Fintype.card P.Row * c + 13` calls. -/
theorem simP_isBounded (encS : ProbComp P.EncCoins) (H : RowHiding P) {c : ℕ}
    (hc : IsQueryBounded encS c) :
    (simP P encS H).IsBounded (Fintype.card P.Row * c + 13) := by
  have u := uniform_isQueryBounded
  have hs := sendCoinsS_isQueryBounded hc
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => hs.bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by omega), fun q s => ?_⟩
  rcases q with x | q
  · exact .pure _ _
  · exact (simNet_isQueryBounded q s).mono (by omega)

end Budget

end QromOT.BatchOTq.Passive.SimP
