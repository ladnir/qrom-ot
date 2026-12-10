module

public import EchoOT.BatchOTq.Receiver.Hidden.Salt
public import EchoOT.BatchOTq.Common.QueryBound

/-!
# The simulator `simR` of the corrupt-receiver case

`simR P R κ : Simulator P Empty` sits between the adversary and the corruption-routed `fbatchOT`.
It exports the routed network port of `batchOT` and imports the routed network port of `fbatchOT`
(the adversary's inputs for the corrupted receiver, and the backdoor). It mirrors the hidden world
`Hidden.Whid P R` (`Receiver/Hidden/Salt.lean`): it holds its own copy of everything `Whid` keeps
except the sender's input `msgs`, namely the main table `T`, the packet hash `Hb`, the digest coin
`h`, the sender's base labels `r`, salt `η`, rows coin `ξ`, out-salt `ζ`, the hidden coin
`x = (W, oM)`, the phase, the last outgoing flight and the corrupted receiver's last flight.

* **Coherent ports.** `ro mainQuery` applies the XOR gate of `mainFun P T`, `ro bindQuery` that of
  `bindFun P Hb`, on the lent wires, as `Whid` does.
* **Party-port calls of the adversary** for a corrupted party (`.inl (i, x)` on the routed network
  port) are swallowed: the reply is `.inl none`, as in `W₀` and `Whid`, and nothing is forwarded to
  `fbatchOT`, whose `choose` is write-once.
* **Flights 1 and 3.** As `Whid`: flight 2 is the digest coin `h`; flight 4 is the rows part's
  packet `R.pkt T r η ξ f1 ρ` with the hidden tags `tagsO r η T (W (η, ρ, ·)) ρ`, and `Hb` is
  programmed at the packet to `h`.
* **Flight 5** (`simF5`). In phase `wait5`, `simR` asks the backdoor `query` for the status. If the
  sender is not ready (`senderReady = false`), it stalls exactly as `Whid`'s sender does: reply
  `none`, no state change. Otherwise it computes the choice `σ̂ⱼ = π (B r)ⱼ + uⱼ` (`chosen`) from
  flight 5 with its own labels, sends `choose σ̂` for the corrupted receiver, the backdoor
  `deliver`, and the receiver's `query`, which returns `select msgs σ̂`. Flight 6 is
  `(ζ, simF6 r ζ T f5 oM (select msgs σ̂))`, which is `Whid`'s `hiddenF6 r ζ T msgs f5 oM`
  (`simF6_select`).

## Main definitions

* `chosen`, `simF6`: the choice read off flight 5, and flight 6 from the selected vector.
* `SimState`, `simSend`, `simF5`, `simNet`, `simR`.

## Dependence on the rows part

`simR P R` uses `R` in two places only: its init draws the rows coin `ξ` by `R.coinS` (inside
`kInitH P R`), and flight 4's packet is `R.pkt T r η ξ f1 ρ`. It never reads `R` elsewhere, and it
cannot see `Δ`, which the hidden world does not hold.

## Main results

* `simF6_select`: `simF6 … (select msgs (chosen r f5)) = hiddenF6 r ζ T msgs f5 oM`.
* `simR_isBounded`: if `R.coinS` makes at most `c` calls, `(simR P R κ).IsBounded (c + 8)`: the
  initial sampler makes `c + 8` calls (eight uniform draws and the rows coin), and each activation
  at most four (flight 5's `query`, `choose`, `deliver`, `query`).

Step 8, `Receiver/Ideal.lean`, proves that the ideal execution with `simR P R` is the adversary in
front of `Whid P R`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Sim

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Hidden
open EchoOT.BatchOTq.Receiver.HiddenSpike (yj hiddenF6)

variable {P : Params}

/-! ### The choice and flight 6 -/

/-- The choice that the corrupted receiver's flight 5 commits to, read with the sender's base labels
`r`: `σ̂ⱼ = π (B r)ⱼ + uⱼ`. -/
def chosen (r : P.Row → P.L) (f5 : P.Flight5) : P.Choice :=
  fun j => P.π (yj r f5 j) + f5.2 j

/-- Flight 6's pairs from the selected vector `v`: at the chosen index, `vⱼ` masked by the output
hash at `(B r)ⱼ`; elsewhere `oM j`. -/
def simF6 (r : P.Row → P.L) (ζ : P.OutSalt) (T : P.Table) (f5 : P.Flight5) (oM : Fin P.n → P.M)
    (v : P.Output) : Fin P.n → ZMod 2 → P.M :=
  fun j h => if h = chosen r f5 j then v j + T.out ζ j (P.π (yj r f5 j)) (yj r f5 j) else oM j

/-- **Flight 6 from the selected vector is the hidden flight 6.** -/
theorem simF6_select (r : P.Row → P.L) (ζ : P.OutSalt) (T : P.Table) (msgs : P.Pairs)
    (f5 : P.Flight5) (oM : Fin P.n → P.M) :
    simF6 r ζ T f5 oM (select msgs (chosen r f5)) = hiddenF6 r ζ T msgs f5 oM := by
  funext j h
  simp only [simF6, hiddenF6, chosen, select]
  by_cases hh : h = P.π (yj r f5 j) + f5.2 j
  · subst hh; simp only [↓reduceIte]
  · simp only [hh, ↓reduceIte]

/-! ### The imported port: the routed network port of `fbatchOT` -/

variable (P) in
/-- The queries of `fbatchOT`'s routed network port. -/
abbrev FQ : Type := RoutedNetQ 2 (BatchInput P) OTBackdoor

variable (P) in
/-- The replies of `fbatchOT`'s routed network port. -/
abbrev FRep : Type := RoutedNetR (OTOutput P.Output) OTBackdoorReply

variable (P) in
/-- `fbatchOT`'s routed network port lends nothing. -/
abbrev FLend : FQ P → Type := Sum.elim (LP P) (fun _ : OTBackdoor => Empty)

variable (P) in
/-- The specification of `fbatchOT`'s routed network port. -/
abbrev FSpec : FQ P → Type := netSpec (FQ P) (FRep P)

/-- The (empty) lent wires of a call of `fbatchOT`'s routed network port. -/
def noWires {V : Type} : (g : FQ P) → FLend P g ↪ V
  | .inl _ => ⟨Empty.elim, by intro a; exact a.elim⟩
  | .inr _ => ⟨Empty.elim, by intro a; exact a.elim⟩

/-- A call of `fbatchOT`'s routed network port. -/
def callF {V : Type} (g : FQ P) : ProbOracleComp (QPorts V (FLend P) (FSpec P)) (FRep P) :=
  ProbOracleComp.query (spec := QPorts V (FLend P) (FSpec P)) (.inr ⟨g, noWires g⟩)

/-- Whether a backdoor reply says that the sender has given its input. -/
def ready : FRep P → Bool
  | .inr (.status st) => st.senderReady
  | _ => false

/-! ### The simulator's state and steps -/

variable (P) in
/-- The simulated sender's phase: the flight it expects next. -/
inductive SPhase : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Received flight 1 `f1`; expects flight 3. -/
  | wait3 (f1 : P.Flight1)
  /-- Sent flight 4; expects flight 5. -/
  | wait5
  /-- Sent flight 6, for the flight 5 `f5`. -/
  | done (f5 : P.Flight5)

variable (P) in
/-- **The simulator's state**: its own copy of the hidden world's state, without the input `msgs`.
-/
structure SimState (R : RowsPart P) : Type where
  /-- The main table. -/
  T : P.Table
  /-- The sender's base labels. -/
  r : P.Row → P.L
  /-- The packet salt. -/
  η : P.Salt
  /-- The rows part's coin. -/
  ξ : R.Coin
  /-- The out-salt. -/
  ζ : P.OutSalt
  /-- The hidden coin: the opposite tags `W` and the unselected final ciphertexts `oM`. -/
  x : HX P
  /-- The flight the simulated sender expects next. -/
  phase : SPhase P
  /-- The simulated sender's last outgoing flight. -/
  out : Option (Flight P)
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The digest coin. -/
  h : BitVec P.wb
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

variable {R : RowsPart P}

/-- **Flight 5.** Ask the backdoor whether the sender is ready; stall if not. Otherwise choose
`σ̂ = chosen r f5` for the corrupted receiver, deliver, and read the receiver's output, the selected
vector, from which flight 6 is formed. -/
def simF5 {V : Type} (s : SimState P R) (f5 : P.Flight5) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P R) := do
  let st ← callF (.inr .query)
  if ready st then
    let _ ← callF (.inl (1, .choose (chosen s.r f5)))
    let _ ← callF (.inr .deliver)
    let o ← callF (.inl (1, .query))
    match o with
    | .inl (some (.delivered v)) =>
      return (some (.f6 (s.ζ, simF6 s.r s.ζ s.T f5 s.x.2 v)),
        { s with phase := .done f5, out := some (.f6 (s.ζ, simF6 s.r s.ζ s.T f5 s.x.2 v)) })
    | _ => return (none, s)
  else return (none, s)

/-- **The simulated sender** processes the flight `m`, as `Whid`'s sender (`hSend (hidF P)`), with
flight 5 answered through `fbatchOT` (`simF5`). -/
def simSend {V : Type} (s : SimState P R) (m : Flight P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P R) :=
  match s.phase, m with
  | .wait1, .f1 f1 => pure (some (.f2 s.h), { s with phase := .wait3 f1, out := some (.f2 s.h) })
  | .wait3 f1, .f3 ρ =>
    pure (some (.f4 (R.pkt s.T s.r s.η s.ξ f1 ρ, (hidF P).tags s.x s.r s.η s.T ρ)),
      { s with phase := .wait5,
               out := some (.f4 (R.pkt s.T s.r s.η s.ξ f1 ρ, (hidF P).tags s.x s.r s.η s.T ρ)),
               Hb := Function.update s.Hb (R.pkt s.T s.r s.η s.ξ f1 ρ) s.h })
  | .wait5, .f5 f5 => simF5 s f5
  | _, _ => pure (none, s)

/-- A network call of the simulator. -/
noncomputable def simNet : (q : NetQ P) → SimState P R →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R)
  | .deliver i, s =>
    if i = 0 then
      match s.rOut with
      | some m => Prod.map .inr id <$> simSend s m
      | none => pure (.inr none, s)
    else pure (.inr none, s)
  | .read i, s => pure (.inr (if i = 0 then s.out else s.rOut), s)
  | .inject i m, s =>
    if i = 0 then pure (.inr none, s)
    else Prod.map .inr id <$> simSend { s with rOut := some m } m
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

/-- The simulator's phase for a phase of the hidden world: forget the input. -/
def phOf : HPhase P → SPhase P
  | .wait1 => .wait1
  | .wait3 f1 => .wait3 f1
  | .wait5 => .wait5
  | .done f5 _ => .done f5

/-- The simulator's state for a state `k` of the hidden core and the main table `T`. -/
def simOf (k : HState P R (HX P)) (T : P.Table) : SimState P R :=
  ⟨T, k.r, k.η, k.ξ, k.ζ, k.x, phOf k.phase, k.out, k.Hb, k.h, k.rOut⟩

variable [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (P R) in
/-- **The simulator** of the corrupt-receiver case, for the rows part `R`. It does not depend on
`κ`. Its coins are those of the hidden world: `kInitH P R`, then a uniform main table. -/
noncomputable def simR (_κ : ℕ) : Simulator P Empty where
  State := SimState P R
  init := do
    let k ← kInitH P R
    let T ← ProbComp.uniform P.Table
    return simOf k T
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr q => fun s => simNet q s

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

omit [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- Flight 5 makes at most four calls of `fbatchOT`. -/
theorem simF5_isQueryBounded {V : Type} (s : SimState P R) (f5 : P.Flight5) :
    IsQueryBounded (simF5 (V := V) s f5) 4 := by
  refine (IsCostBounded.query _).bind (m := 3) fun st => ?_
  split
  · refine (IsCostBounded.query _).bind (m := 2) fun _ => ?_
    refine (IsCostBounded.query _).bind (m := 1) fun _ => ?_
    refine (IsCostBounded.query _).bind (m := 0) fun o => ?_
    split <;> exact .pure _ _
  · exact .pure _ _

omit [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- A simulated sender step makes at most four calls. -/
theorem simSend_isQueryBounded {V : Type} (s : SimState P R) (m : Flight P) :
    IsQueryBounded (simSend (V := V) s m) 4 := by
  obtain ⟨T, r, η, ξ, ζ, x, ph, out, Hb, h, rOut⟩ := s
  cases ph <;> cases m <;> first
    | exact .pure _ _
    | exact simF5_isQueryBounded _ _

omit [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- A network call of the simulator makes at most four calls. -/
theorem simNet_isQueryBounded (q : NetQ P) (s : SimState P R) :
    IsQueryBounded (simNet q s) 4 := by
  cases q with
  | deliver i =>
    simp only [simNet]
    split
    · split
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simSend_isQueryBounded _ _)
      · exact .pure _ _
    · exact .pure _ _
  | read i => exact .pure _ _
  | inject i m =>
    simp only [simNet]
    split
    · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simSend_isQueryBounded _ _)
  | ro c =>
    cases c <;> exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

variable (P R) in
/-- **The simulator's budget**: if the rows part's coin takes at most `c` calls, every activation
of `simR` and its initial sampler make at most `c + 8` calls. -/
theorem simR_isBounded {c : ℕ} (hc : IsQueryBounded R.coinS c) (κ : ℕ) :
    (simR P R κ).IsBounded (c + 8) := by
  have u := uniform_isQueryBounded
  have hb : IsQueryBounded (baseS R) (c + 4) :=
    ((u _).bind fun _ => (u _).bind fun _ => hc.bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  have hx : IsQueryBounded (xH P) 2 :=
    ((u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  have hk : IsQueryBounded (kInitH P R) (c + 7) :=
    (hb.bind fun _ => hx.bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono
      (by omega)
  refine ⟨(hk.bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega),
    fun q s => ?_⟩
  rcases q with x | q
  · exact .pure _ _
  · exact (simNet_isQueryBounded q s).mono (by omega)

end Budget

end EchoOT.BatchOTq.Receiver.Sim
