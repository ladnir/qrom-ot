module

public import QromOT.Security.Sender.Outer
public import QromOT.Security.Receiver.Sim

/-!
# The simulator `simS` of the corrupt-sender case

`simS P keyS scfg : Simulator P Empty` sits between the adversary and the corruption-routed
`fbatchOT` when the sender is corrupted. It exports the routed network port of `batchOT` and
imports the routed network port of `fbatchOT` (the inputs of the corrupted sender, and the
backdoor). It plays the honest receiver without its input `σ`, as hybrid 11 does
(`SOuter … HybCfg.h11`: cells programmed at flight 1, no refresh, honest opposite keys, lazy `b` and
`ab`, the `sim` back end, no consistency requirement).

## State

Its own emulation of the random oracle (the main table `T` and the packet hash `Hb`), the flight-1
nonce `n`, the key coins of both branches of every row, the check seed `ρ`, its own raw choice `b`
and output-map seed `ab` (drawn at the decision), the receiver's phase (which records the digest
`h` from flight 3 on, and the opening `f4` from the decision on), the receiver's last outgoing
flight, the corrupted sender's last injected flight, and after flight 5 the correction `u`, the
class `D` and the output labels `y*` (`SimFin`). It has no `σ`.

## Behaviour

* **Coherent ports.** `ro mainQuery` applies the XOR gate of `mainFun P T`, `ro bindQuery` that of
  `bindFun P Hb`.
* **Party-port calls of the adversary** for a party are swallowed (`.inl none`): `π` ignores them
  for the corrupted sender, and forwarding them would use up `fbatchOT`'s write-once `send`.
* **Flight 1** (`deliver 1` at `start`): flight 1 is read from the nonce, and the four cells of
  every row are programmed with both honest keys (`simFlight1`), as `front1` of hybrid 11.
* **Flight 3**: `f3 ρ`, and the digest is recorded (`simFlight3`).
* **The decision** (flight 4 at `wait4 h`, `simDecision`): `simS` asks the backdoor `query` for the
  status. If the receiver has not given its input (`receiverReady = false`) it stalls, as the real
  receiver does. Otherwise it draws `b` and `ab` and runs `simAccept` with its own `b` and the hash
  value `Hb f4.1` (`simDecideS`). On acceptance it draws a uniform `u` and sends flight 5
  `(ab, u)`; on rejection it calls the backdoor `abort`, as the real receiver goes `aborted`.
* **Flight 6** (`simFlight6`): it sends `(0, send (simPairs …))`, both effective messages of every
  position, for the corrupted sender, then the backdoor `deliver`. A missing flight 6 stalls.

## Main definitions

* `recvReady`, `SPh`, `SimState`, `honestKeys`, `simFlight1`, `simFlight3`, `SimState.sc`,
  `simDecideS`, `simDecision`, `simFlight6`, `simRecv`, `simNet`, `simInit`, `simS`.

## Main results

* `simS_isBounded`: if `keyS` makes at most `c` calls, every activation of `simS` and its initial
  sampler make at most `Fintype.card (P.Row × ZMod 2) * c + 5` calls.

Step 12, `Sender/SimS/Ideal.lean`, proves that the ideal execution with `simS` is the adversary in
front of hybrid 11.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.SimS

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Sender
open QromOT.BatchOTq.Receiver.Sim (FQ FRep FLend FSpec callF)

variable {P : Params}

/-- Whether a backdoor reply says that the receiver has given its input. -/
def recvReady : FRep P → Bool
  | .inr (.status st) => st.receiverReady
  | _ => false

variable (P) in
/-- The simulated receiver's phase. From flight 3 on it records the digest `h`; from the decision on
also the opening `f4`. -/
inductive SPh : Type
  /-- Has not sent flight 1. -/
  | start
  /-- Sent flight 1; expects flight 2. -/
  | wait2
  /-- Sent flight 3 after the digest `h`; expects flight 4. -/
  | wait4 (h : P.Flight2)
  /-- Accepted the opening `f4` and sent flight 5; expects flight 6. -/
  | wait6 (h : P.Flight2) (f4 : P.Flight4)
  /-- Received flight 6. -/
  | done (h : P.Flight2) (f4 : P.Flight4)
  /-- Rejected the opening `f4`. -/
  | aborted (h : P.Flight2) (f4 : P.Flight4)

variable (P) in
/-- **The simulator's state.** -/
structure SimState : Type where
  /-- The main table of its oracle emulation. -/
  T : P.Table
  /-- The packet hash of its oracle emulation. -/
  Hb : P.BindTable
  /-- The flight-1 nonce. -/
  n : FirstNonce P
  /-- The key coins of both branches of every row. -/
  k : P.Row × ZMod 2 → P.KeyCoins
  /-- The check seed. -/
  ρ : P.Seed
  /-- Its own raw choice, drawn at the decision. -/
  b : Option (P.Row → ZMod 2)
  /-- Its own output-map seed, drawn at the decision. -/
  ab : Option P.OutSeed
  /-- The simulated receiver's phase. -/
  phase : SPh P
  /-- The simulated receiver's last outgoing flight. -/
  out : Option (Flight P)
  /-- The corrupted sender's last injected flight. -/
  sOut : Option (Flight P)
  /-- After flight 5: the correction `u`, the class `D`, the output labels `y*`. -/
  fin : Option (SimFin P)

/-! ### The steps -/

/-- Both honest keys of every row, on the setup of `T`. -/
def honestKeys (T : P.Table) (k : P.Row × ZMod 2 → P.KeyCoins) : P.Row → ZMod 2 → P.Key :=
  fun i a => P.pubKey (T.setup i) (k (i, a))

/-- **Flight 1**: read from the nonce; the four cells of every row are programmed with both honest
keys. -/
def simFlight1 (s : SimState P) : NetR P × SimState P :=
  (some (.f1 (firstFlight s.n)),
    { s with
      T := programFirst s.T (firstFlight s.n) (firstPads s.n) (honestKeys s.T s.k)
      phase := .wait2
      out := some (.f1 (firstFlight s.n)) })

/-- **Flight 3**, on the digest `h`: `f3 ρ`; the digest is recorded. -/
def simFlight3 (s : SimState P) (h : P.Flight2) : NetR P × SimState P :=
  (some (.f3 s.ρ), { s with phase := .wait4 h, out := some (.f3 s.ρ) })

/-- The coins of the old games with raw choice `b` and output-map seed `ab`. -/
def SimState.sc (s : SimState P) (b : P.Row → ZMod 2) (ab : P.OutSeed) : SimCoins P :=
  ⟨s.n, b, s.k, s.ρ, ab, 0⟩

/-- **The decision**, on the opening `f4` after the digest `h`: `b` and `ab` are drawn (if not
yet), `simAccept` runs with the simulator's own `b` and the hash value `Hb f4.1`; on acceptance a
uniform correction `u`, flight 5 `(ab, u)`, and the class and output labels for flight 6; on
rejection the phase `aborted` and no reply. -/
noncomputable def simDecideS [Nonempty P.OutSeed] (scfg : SimConfig P) (s : SimState P)
    (h : P.Flight2) (f4 : P.Flight4) : ProbComp (NetR P × SimState P) := do
  let b ← drawOpt s.b
  let ab ← drawOpt s.ab
  let sc := s.sc b ab
  if simAccept s.T sc false none (some h) (some f4) (s.Hb f4.1) = true then do
    let u ← ProbComp.uniform (Fin P.n → ZMod 2)
    let V := s.T.viewAt f4.1.1 sc.ρ
    let fin : SimFin P :=
      ⟨u, (findClass scfg V sc.coins f4 sc.b).getD 0, outLabel V sc.coins f4 sc.b sc.ab⟩
    return (some (.f5 (sc.ab, u)),
      { s with b := some b, ab := some ab, phase := .wait6 h f4, out := some (.f5 (sc.ab, u)),
               fin := some fin })
  else return (none, { s with b := some b, ab := some ab, phase := .aborted h f4 })

/-- **The decision against `fbatchOT`.** Ask the backdoor for the status; stall if the receiver has
not given its input. Otherwise decide (`simDecideS`); on rejection, call the backdoor `abort`. -/
noncomputable def simDecision [Nonempty P.OutSeed] {V : Type} (scfg : SimConfig P)
    (s : SimState P) (h : P.Flight2) (f4 : P.Flight4) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P) := do
  let st ← callF (.inr .query)
  if recvReady st then
    let r ← ProbOracleComp.sample (simDecideS scfg s h f4)
    match r.1 with
    | some _ => return r
    | none => do
      let _ ← callF (.inr .abort)
      return r
  else return (none, s)

/-- **Flight 6**: both effective messages of every position, sent for the corrupted sender, then
the backdoor `deliver`. -/
def simFlight6 {V : Type} (s : SimState P) (h : P.Flight2) (f4 : P.Flight4) (f6 : P.Flight6) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P) :=
  match s.fin with
  | some fin => do
    let _ ← callF (.inl (0, .send (simPairs (s.T.out f6.1) fin.D fin.ystar fin.u f6.2)))
    let _ ← callF (.inr .deliver)
    return (none, { s with phase := .done h f4 })
  | none => return (none, s)

/-- **The simulated receiver** processes the flight `m`. -/
noncomputable def simRecv [Nonempty P.OutSeed] {V : Type} (scfg : SimConfig P) (s : SimState P)
    (m : Flight P) : ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P) :=
  match s.phase, m with
  | .wait2, .f2 h => pure (simFlight3 s h)
  | .wait4 h, .f4 f4 => simDecision scfg s h f4
  | .wait6 h f4, .f6 f6 => simFlight6 s h f4 f6
  | _, _ => pure (none, s)

/-- A network call of the simulator. -/
noncomputable def simNet [Nonempty P.OutSeed] (scfg : SimConfig P) : (q : NetQ P) → SimState P →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P)
  | .deliver i, s =>
    if i = 1 then
      match s.phase with
      | .start => pure (.inr (simFlight1 s).1, (simFlight1 s).2)
      | _ =>
        match s.sOut with
        | some m => Prod.map .inr id <$> simRecv scfg s m
        | none => pure (.inr none, s)
    else pure (.inr none, s)
  | .read i, s => pure (.inr (if i = 0 then s.sOut else s.out), s)
  | .inject i m, s =>
    if i = 0 then Prod.map .inr id <$> simRecv scfg { s with sOut := some m } m
    else pure (.inr none, s)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .mainQuery)) (FLend P) (FSpec P))
      (.inl (mainGateOp P s.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .bindQuery)) (FLend P) (FSpec P))
      (.inl (bindGateOp P s.Hb Function.Embedding.inr))
    return (.inr none, s)

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- The simulator's coins: the packet hash, the main table, the nonce, the key coins of both
branches (by `keyS`), the check seed. `b` and `ab` are drawn at the decision. -/
noncomputable def simInit (keyS : ProbComp P.KeyCoins) : ProbComp (SimState P) := do
  let Hb ← ProbComp.uniform P.BindTable
  let T ← ProbComp.uniform P.Table
  let n ← ProbComp.uniform (FirstNonce P)
  let k ← samplePi keyS
  let ρ ← ProbComp.uniform P.Seed
  return ⟨T, Hb, n, k, ρ, none, none, .start, none, none, none⟩

variable (P) in
/-- **The simulator** of the corrupt-sender case. -/
noncomputable def simS (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) : Simulator P Empty where
  State := SimState P
  init := simInit P keyS
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr q => fun s => simNet scfg q s

end Machine

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

/-- The decision draws at most three coins. -/
theorem simDecideS_isQueryBounded [Nonempty P.OutSeed] (scfg : SimConfig P) (s : SimState P)
    (h : P.Flight2) (f4 : P.Flight4) : IsQueryBounded (simDecideS scfg s h f4) 3 := by
  refine (drawOpt_isQueryBounded _).bind (m := 2) fun b => ?_
  refine (drawOpt_isQueryBounded _).bind (m := 1) fun ab => ?_
  dsimp only
  split
  · exact ((uniform_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono
      (by omega)
  · exact .pure _ _

/-- The decision against `fbatchOT` makes at most five calls. -/
theorem simDecision_isQueryBounded [Nonempty P.OutSeed] {V : Type} (scfg : SimConfig P)
    (s : SimState P) (h : P.Flight2) (f4 : P.Flight4) :
    IsQueryBounded (simDecision (V := V) scfg s h f4) 5 := by
  refine (IsCostBounded.query _).bind (m := 4) fun st => ?_
  split
  · refine (isQueryBounded_sample (simDecideS_isQueryBounded scfg s h f4)).bind (m := 1)
      fun r => ?_
    split
    · exact .pure _ _
    · exact ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · exact .pure _ _

/-- Flight 6 makes at most two calls. -/
theorem simFlight6_isQueryBounded {V : Type} (s : SimState P) (h : P.Flight2) (f4 : P.Flight4)
    (f6 : P.Flight6) : IsQueryBounded (simFlight6 (V := V) s h f4 f6) 2 := by
  unfold simFlight6
  split
  · exact (IsCostBounded.query _).bind (m := 1) fun _ =>
      ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · exact .pure _ _

/-- A simulated receiver step makes at most five calls. -/
theorem simRecv_isQueryBounded [Nonempty P.OutSeed] {V : Type} (scfg : SimConfig P)
    (s : SimState P) (m : Flight P) : IsQueryBounded (simRecv (V := V) scfg s m) 5 := by
  unfold simRecv
  split
  · exact .pure _ _
  · exact simDecision_isQueryBounded scfg _ _ _
  · exact (simFlight6_isQueryBounded _ _ _ _).mono (by omega)
  · exact .pure _ _

/-- A network call of the simulator makes at most five calls. -/
theorem simNet_isQueryBounded [Nonempty P.OutSeed] (scfg : SimConfig P) (q : NetQ P)
    (s : SimState P) : IsQueryBounded (simNet scfg q s) 5 := by
  cases q with
  | deliver i =>
    simp only [simNet]
    split
    · split
      · exact .pure _ _
      · split
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simRecv_isQueryBounded _ _ _)
        · exact .pure _ _
    · exact .pure _ _
  | read i => exact .pure _ _
  | inject i m =>
    simp only [simNet]
    split
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simRecv_isQueryBounded _ _ _)
    · exact .pure _ _
  | ro c =>
    cases c <;> exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- **The simulator's budget**: if `keyS` makes at most `c` calls, every activation of `simS` and
its initial sampler make at most `Fintype.card (P.Row × ZMod 2) * c + 5` calls. -/
theorem simS_isBounded (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) {c : ℕ}
    (hc : IsQueryBounded keyS c) :
    (simS P keyS scfg).IsBounded (Fintype.card (P.Row × ZMod 2) * c + 5) := by
  have u := uniform_isQueryBounded
  have hk := samplePi_isQueryBounded (ι := P.Row × ZMod 2) hc
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => hk.bind fun _ =>
      (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega), fun q s => ?_⟩
  rcases q with x | q
  · exact .pure _ _
  · exact (simNet_isQueryBounded scfg q s).mono (by omega)

end Budget

end QromOT.BatchOTq.Sender.SimS
