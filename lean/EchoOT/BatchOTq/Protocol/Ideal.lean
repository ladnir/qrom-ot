module

public import EchoOT.BatchOT.Model.Honest
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer

/-!
# The ideal batch oblivious transfer `fbatchOT`

`fbatchOT P` is cslib's `fot` (`CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`) for a
batch: a classical `IdealFunctionality 2` with the same conventions, records and backdoor. The
only change is that the inputs are vectors.

* Sender `0` gives `send (msgs : P.Pairs)`; receiver `1` gives `choose (σ : P.Choice)` and polls
  with `query`. Both inputs are write-once, and an input from the wrong party is ignored.
* `query` returns `receiverOutput`: `none` before release or abort,
  `some (.delivered (select msgs σ))` after `deliver`, `some .aborted` after `abort`, with
  `select msgs σ = fun j => msgs j (σ j)`.
* The backdoor is `fot`'s: `query` reads the four status flags (`OTStatus`), `deliver` acts only
  once both inputs are present and there has been no abort, and `abort` acts only before
  delivery. Delivery and abort cover the whole batch.

The steps are pure functions (`inputStep`, `backdoorStep`); `fbatchOT` returns them with `pure`.

## Main results

* `receiverOutput_deliver`: after an effective `deliver`, the receiver's output is the selected
  vector.
* `BatchState.monotone_inputStep`, `BatchState.monotone_backdoorStep`: one step is monotone
  (`BatchState.Monotone`, the twin of `OTState.Monotone`): inputs are write-once, `delivered` and
  `aborted` are sticky.
* `BatchState.monotone_of_mem_support_runFrom`: the same across any program run against the
  corruption-routed ideal protocol, as `OTState.monotone_of_mem_support_runFrom`.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Cslib Cslib.Crypto.Protocols.UC

variable (P : Params)

/-! ### Inputs and state -/

/-- Party-port inputs: sender `0` gives `send msgs`; receiver `1` gives `choose σ` and polls with
`query`. -/
inductive BatchInput : Type
  /-- The sender's message pairs. -/
  | send (msgs : P.Pairs)
  /-- The receiver's choice vector. -/
  | choose (σ : P.Choice)
  /-- The receiver's poll for its output. -/
  | query

/-- The functionality's state, as `OTState`. -/
structure BatchState : Type where
  /-- The sender's pairs, write-once. -/
  senderMsgs : Option P.Pairs := none
  /-- The receiver's choice, write-once. -/
  receiverChoice : Option P.Choice := none
  /-- Whether the output was released to the receiver. -/
  delivered : Bool := false
  /-- Whether the transfer was aborted. -/
  aborted : Bool := false

variable {P}

/-- The selected vector `fun j => msgs j (σ j)`. -/
def select (msgs : P.Pairs) (σ : P.Choice) : P.Output := fun j => msgs j (σ j)

namespace BatchState

/-- The status flags, as `OTState.status`. -/
def status (s : BatchState P) : OTStatus where
  senderReady := s.senderMsgs.isSome
  receiverReady := s.receiverChoice.isSome
  delivered := s.delivered
  aborted := s.aborted

/-- The receiver's output on `query`, as `OTState.receiverOutput`. -/
def receiverOutput (s : BatchState P) : Option (OTOutput P.Output) :=
  if s.aborted then some .aborted
  else if s.delivered then
    match s.senderMsgs, s.receiverChoice with
    | some msgs, some σ => some (.delivered (select msgs σ))
    | _, _ => none
  else none

/-- Monotonicity across steps, as `OTState.Monotone`: inputs are write-once, and `delivered` and
`aborted` are sticky. -/
structure Monotone (s s' : BatchState P) : Prop where
  senderMsgs_lock : ∀ msgs, s.senderMsgs = some msgs → s'.senderMsgs = some msgs
  receiverChoice_lock : ∀ σ, s.receiverChoice = some σ → s'.receiverChoice = some σ
  delivered_mono : s.delivered = true → s'.delivered = true
  aborted_mono : s.aborted = true → s'.aborted = true

theorem Monotone.refl (s : BatchState P) : Monotone s s :=
  ⟨fun _ h => h, fun _ h => h, id, id⟩

theorem Monotone.trans {a b c : BatchState P} (hab : Monotone a b) (hbc : Monotone b c) :
    Monotone a c :=
  ⟨fun m h => hbc.1 m (hab.1 m h), fun σ h => hbc.2 σ (hab.2 σ h), fun h => hbc.3 (hab.3 h),
    fun h => hbc.4 (hab.4 h)⟩

end BatchState

/-! ### The steps -/

/-- One party input, as `fot.onInput`: party `0` may `send` once; party `1` may `choose` once and
`query`; every other input is ignored. -/
def inputStep (i : Fin 2) (x : BatchInput P) (s : BatchState P) :
    Option (OTOutput P.Output) × BatchState P :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.senderMsgs.isNone then (none, { s with senderMsgs := some msgs }) else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose σ =>
      if s.receiverChoice.isNone then (none, { s with receiverChoice := some σ }) else (none, s)
    | .query => (s.receiverOutput, s)
    | _ => (none, s)

/-- One backdoor query, as `fot.onBackdoor`. -/
def backdoorStep (q : OTBackdoor) (s : BatchState P) : OTBackdoorReply × BatchState P :=
  match q with
  | .query => (.status s.status, s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (.ack, { s with delivered := true })
    else (.ack, s)
  | .abort => if !s.delivered then (.ack, { s with aborted := true }) else (.ack, s)

variable (P) in
/-- **The ideal batch oblivious transfer**: `fot` with vector inputs. -/
def fbatchOT :
    IdealFunctionality 2 (BatchInput P) (OTOutput P.Output) OTBackdoor OTBackdoorReply where
  State := BatchState P
  init _ _ := pure {}
  onInput i x s := pure (inputStep i x s)
  onBackdoor q s := pure (backdoorStep q s)

/-! ### Lemmas -/

/-- **The output after delivery**: an effective `deliver` releases the selected vector. -/
theorem receiverOutput_deliver (s : BatchState P) (msgs : P.Pairs) (σ : P.Choice)
    (hm : s.senderMsgs = some msgs) (hc : s.receiverChoice = some σ) (ha : s.aborted = false) :
    (backdoorStep .deliver s).2.receiverOutput = some (.delivered (select msgs σ)) := by
  simp [backdoorStep, BatchState.receiverOutput, hm, hc, ha]

/-- `deliver` changes nothing unless both inputs are present and there was no abort. -/
theorem backdoorStep_deliver_of_not (s : BatchState P)
    (h : ¬(s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted) = true) :
    backdoorStep .deliver s = (.ack, s) := by
  simp [backdoorStep, h]

/-- `abort` changes nothing after delivery. -/
theorem backdoorStep_abort_of_delivered (s : BatchState P) (h : s.delivered = true) :
    backdoorStep .abort s = (.ack, s) := by
  simp [backdoorStep, h]

namespace BatchState

/-- **A party input is monotone.** -/
theorem monotone_inputStep (i : Fin 2) (x : BatchInput P) (s : BatchState P) :
    Monotone s (inputStep i x s).2 := by
  by_cases hi : i = 0 <;> cases x <;> simp only [inputStep, hi, ↓reduceIte] <;>
    (try split_ifs with h) <;>
    first
    | exact Monotone.refl s
    | exact ⟨fun _ hm => by simp [hm] at h, fun _ h => h, id, id⟩
    | exact ⟨fun _ h => h, fun _ hc => by simp [hc] at h, id, id⟩

/-- **A backdoor query is monotone.** -/
theorem monotone_backdoorStep (q : OTBackdoor) (s : BatchState P) :
    Monotone s (backdoorStep q s).2 := by
  cases q <;> dsimp only [backdoorStep] <;> (try split_ifs) <;>
    first
    | exact Monotone.refl s
    | exact ⟨fun _ h => h, fun _ h => h, fun _ => rfl, id⟩
    | exact ⟨fun _ h => h, fun _ h => h, id, fun _ => rfl⟩

/-- **Write-once inputs and sticky flags across any program**, as
`OTState.monotone_of_mem_support_runFrom`: every final state reachable by a program run against the
corruption-routed ideal protocol is monotone over the starting state. -/
theorem monotone_of_mem_support_runFrom {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output)
        (RoutedNetQ 2 (BatchInput P) OTBackdoor) (RoutedNetR (OTOutput P.Output) OTBackdoorReply))
      α)
    (s : BatchState P) {x : α × BatchState P}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbatchOT P).toProtocol κ C)).runFrom prog s)).support) :
    Monotone s x.2 :=
  corruptRouter_invariant_of_mem_support_runFrom C ((fbatchOT P).toProtocol κ C) Monotone
    Monotone.refl (fun hab hbc => hab.trans hbc)
    (fun q₀ s r hr => by
      have hpure : ∀ {β : Type} {x y : β},
          y ∈ (Machine.closeEval (ProbOracleComp.sample (pure x))).support → y = x := fun h => by
        rwa [ProbOracleComp.sample_pure, Machine.mem_support_closeEval_pure] at h
      rcases q₀ with ⟨i, x⟩ | q
      · obtain rfl := hpure (β := Option (OTOutput P.Output) × BatchState P) hr
        exact monotone_inputStep i x s
      · obtain rfl := hpure (β := OTBackdoorReply × BatchState P) hr
        exact monotone_backdoorStep q s)
    prog s hx

end BatchState

end EchoOT.BatchOTq
