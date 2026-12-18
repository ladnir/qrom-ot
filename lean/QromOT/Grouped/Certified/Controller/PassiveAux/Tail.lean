import QromOT.Grouped.Certified.Controller.Ideal
import QromOT.Grouped.Certified.Honest.Party
import QromOT.Grouped.Certified.Compile.Vector

/-! # X3h0: the passive simulator step `Sim.honest`, typed and on memory words

`Sim.honest q m` (`Grouped/Controller.lean`) is: one status query, the real network activation
`network ∅ q (freshMem m ready)` on the memory with zero inputs where the ideal inputs are
present, then at most one backdoor signal (`abort` or `deliver`) when the receiver phase has just
become `done`.

* `freshMem`, `passiveSig`, `honestTail`, **`honest_eq`**: `Sim.honest` in this three-part form;
* `freshW` (`freshW_word`, `freshW_lift`): the fresh memory word from the memory word and the two
  readiness bits, by two slot updates;
* `doneW`, `deliveredW` (`doneW_word`, `deliveredW_word`, `*_lift`): the tests of the tail, read
  from the phase slot of a memory word.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.ControllerPassive
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice put tag slice_lift put_lift tag_ppt word_some word_none)
open HonestQPTField (branch branch_lift)
open Wire (fields)
open State (memPairsSlot memChoiceSlot memPhase otOutput phase uniform_pairs uniform_choice
  uniform_otOutput memoryCode)
open HonestParty (phaseWord phaseWord_exact)

/-! ## The typed step -/

section Typed
variable {k : ℕ}

/-- The memory with zero inputs where the ideal inputs are present. -/
def freshMem (m : (shape k).Memory) (ready : Bool × Bool) : (shape k).Memory :=
  {m with pairs := if ready.1 then some 0 else none,
          choice := if ready.2 then some 0 else none}

/-- The backdoor signal after an activation, from the phases before and after. -/
def passiveSig : Phase (batch k) → Phase (batch k) → Option OTBackdoor
  | .done _, _ => none
  | _, .done .aborted => some .abort
  | _, .done (.delivered _) => some .deliver
  | _, _ => none

/-- The tail of `Sim.honest`: the signal, if any, then the activation result. -/
def honestTail (m : (shape k).Memory) (r : Shape.Step (shape k)) :
    Sim.Code (shape k) (Shape.Step (shape k)) :=
  match passiveSig m.phase r.2.phase with
  | none => pure r
  | some b => Sim.signal b >>= fun _ => pure r

/-- **`Sim.honest` in three parts**: status, network activation, tail. -/
theorem honest_eq (q : (shape k).Schedule) (m : (shape k).Memory) :
    Sim.honest q m = Sim.status >>= fun ready =>
      Sim.read (Shape.network ∅ q (freshMem m ready)) >>= honestTail m := by
  unfold Sim.honest
  congr 1
  funext ready
  dsimp only
  congr 1
  funext r
  rcases r with ⟨msg, m'⟩
  unfold honestTail
  dsimp only
  generalize m.phase = a
  generalize m'.phase = b
  rcases a with _ | _ | _ | v <;> rcases b with _ | _ | _ | (_ | _) <;> rfl

end Typed

/-! ## Tests on memory words -/

/-- The phase is `done`. -/
def isDone {k : ℕ} : Phase (batch k) → Bool
  | .done _ => true
  | _ => false

/-- The result is `delivered`. -/
def isDelivered {X : Type} : OTOutput X → Bool
  | .delivered _ => true
  | .aborted => false

/-- `isDone` of the phase of a memory word: the two tag bits of the phase slot. -/
def doneW (k : ℕ) (s : List Bool) : Bool :=
  decide (slice (phaseWord k s) 0 2 = tagWord (3 : Fin 4))

/-- `isDelivered` of a `done` phase of a memory word: the presence bit of its result. -/
def deliveredW (k : ℕ) (s : List Bool) : Bool :=
  branch (slice (phaseWord k s) 2 (otOutput k).width)

private theorem phaseWord_word (k : ℕ) (m : (shape k).Memory) :
    phaseWord k (word (memoryCode k) m) = word (phase k) m.phase :=
  phaseWord_exact k m

theorem doneW_word (k : ℕ) (m : (shape k).Memory) :
    doneW k (word (memoryCode k) m) = isDone m.phase := by
  unfold doneW
  rw [phaseWord_word, State.phase_tag]
  generalize m.phase = p
  rcases p with _ | d | x | v
  · exact (show decide (tagWord (0 : Fin 4) = tagWord 3) = false by decide)
  · exact (show decide (tagWord (1 : Fin 4) = tagWord 3) = false by decide)
  · exact (show decide (tagWord (2 : Fin 4) = tagWord 3) = false by decide)
  · exact (show decide (tagWord (3 : Fin 4) = tagWord 3) = true by decide)

theorem deliveredW_word (k : ℕ) (m : (shape k).Memory) (v : OTOutput (batch k).Output)
    (h : m.phase = .done v) :
    deliveredW k (word (memoryCode k) m) = isDelivered v := by
  unfold deliveredW
  rw [phaseWord_word, h]
  have h2 := State.phase_payload k (.done v)
  change slice (word (phase k) (.done v)) 2 (otOutput k).width = word (otOutput k) v at h2
  rw [h2]
  change (word (option (output (batch k) (fields k))) (State.otOutputEquiv _ v)).headD false = _
  rw [HonestQPTFrame.isSomeWord]
  cases v <;> rfl

section Lift
variable {α : Type} {input : α ↪ List Bool} {κ : α → ℕ} {s : α → List Bool}
  (hk : ComputableInPolyTime κ input encUnary) (hs : ComputableInPolyTime s input encBits)
include hk hs

theorem phaseWord_lift : ComputableInPolyTime (fun a => phaseWord (κ a) (s a)) input encBits :=
  slice_lift hs (memPhase.off_ppt.comp hk) (memPhase.width.comp hk)

theorem doneW_lift : ComputableInPolyTime (fun a => doneW (κ a) (s a)) input encBool :=
  decide_eq' (slice_lift (phaseWord_lift hk hs) (const 0) (const 2)) (const (tagWord (3 : Fin 4)))

theorem deliveredW_lift : ComputableInPolyTime (fun a => deliveredW (κ a) (s a)) input encBool :=
  branch_lift (slice_lift (phaseWord_lift hk hs) (const 2) (uniform_otOutput.width.comp hk))

end Lift

/-! ## The fresh memory word -/

private theorem eq_zeros {X : Type} (c : BitCode X) (x : X) (h : ∀ b ∈ word c x, b = false) :
    word c x = List.replicate c.width false :=
  List.eq_replicate_iff.2 ⟨length_word c x, h⟩

private theorem pi_false {X : Type} (A : BitCode X) (x : X) (h : ∀ b ∈ word A x, b = false)
    (n : ℕ) : ∀ b ∈ word (A.pi n) (fun _ => x), b = false := by
  intro b hb
  rw [Certified.word_pi] at hb
  simp only [List.mem_flatten, List.mem_ofFn] at hb
  obtain ⟨l, ⟨j, rfl⟩, hb⟩ := hb
  exact h b hb

private theorem zmod_false : ∀ b ∈ word zmod2Code (0 : ZMod 2), b = false := by
  decide

theorem pairs_zero (k : ℕ) :
    word (pairs (batch k) (fields k)) 0 = List.replicate (pairs (batch k) (fields k)).width false :=
  eq_zeros _ _ (pi_false _ _ (pi_false _ _ (pi_false _ _ zmod_false _) 2) _)

theorem choice_zero (k : ℕ) :
    word (choice (batch k)) 0 = List.replicate (choice (batch k)).width false :=
  eq_zeros _ _ (pi_false _ _ zmod_false _)

/-- The `pairs` slot of the fresh memory: `some 0` if the sender input is present. -/
def pairsW (k : ℕ) (r : Bool) : List Bool :=
  if r then tag [true] (List.replicate (pairs (batch k) (fields k)).width false)
    (memPairsSlot.field k).width
  else tag [false] [] (memPairsSlot.field k).width

/-- The `choice` slot of the fresh memory: `some 0` if the receiver input is present. -/
def choiceW (k : ℕ) (r : Bool) : List Bool :=
  if r then tag [true] (List.replicate (choice (batch k)).width false)
    (memChoiceSlot.field k).width
  else tag [false] [] (memChoiceSlot.field k).width

theorem pairsW_word (k : ℕ) (r : Bool) :
    pairsW k r = word (memPairsSlot.field k) (if r then some 0 else none) := by
  cases r
  · exact (word_none (pairs (batch k) (fields k))).symm
  · change _ = word (option (pairs (batch k) (fields k))) (some 0)
    rw [word_some, pairs_zero]
    rfl

theorem choiceW_word (k : ℕ) (r : Bool) :
    choiceW k r = word (memChoiceSlot.field k) (if r then some 0 else none) := by
  cases r
  · exact (word_none (choice (batch k))).symm
  · change _ = word (option (choice (batch k))) (some 0)
    rw [word_some, choice_zero]
    rfl

/-- **The fresh memory word**: the two input slots overwritten. -/
def freshW (k : ℕ) (s : List Bool) (r : Bool × Bool) : List Bool :=
  put (put s (memPairsSlot.off k) (memPairsSlot.field k).width (pairsW k r.1))
    (memChoiceSlot.off k) (memChoiceSlot.field k).width (choiceW k r.2)

theorem freshW_word (k : ℕ) (m : (shape k).Memory) (r : Bool × Bool) :
    freshW k (word (memoryCode k) m) r = word (memoryCode k) (freshMem m r) := by
  rw [freshW, pairsW_word, memPairsSlot.put_word, choiceW_word, memChoiceSlot.put_word]
  rfl

theorem freshW_lift {α : Type} {input : α ↪ List Bool} {κ : α → ℕ} {s : α → List Bool}
    {r : α → Bool × Bool} (hk : ComputableInPolyTime κ input encUnary)
    (hs : ComputableInPolyTime s input encBits)
    (hr : ComputableInPolyTime r input (encProd encBool encBool)) :
    ComputableInPolyTime (fun a => freshW (κ a) (s a) (r a)) input encBits := by
  have h1 : ComputableInPolyTime (fun a => (r a).1) input encBool := (fst _ _).comp hr
  have h2 : ComputableInPolyTime (fun a => (r a).2) input encBool := (snd _ _).comp hr
  have hpw := memPairsSlot.width.comp hk
  have hcw := memChoiceSlot.width.comp hk
  have hp : ComputableInPolyTime (fun a => pairsW (κ a) (r a).1) input encBits :=
    ComputableInPolyTime.ite h1
      (tag_ppt (const [true]) ((bitsReplicate false).comp (uniform_pairs.width.comp hk)) hpw)
      (tag_ppt (const [false]) (const []) hpw)
  have hc : ComputableInPolyTime (fun a => choiceW (κ a) (r a).2) input encBits :=
    ComputableInPolyTime.ite h2
      (tag_ppt (const [true]) ((bitsReplicate false).comp (uniform_choice.width.comp hk)) hcw)
      (tag_ppt (const [false]) (const []) hcw)
  exact memChoiceSlot.put_ppt hk (memPairsSlot.put_ppt hk hs hp) hc

end QromOT.BatchOT.Grouped.Lattice.FourWay.ControllerPassive
