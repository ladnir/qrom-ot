import QromOT.Grouped.Certified.Honest.State
import QromOT.Grouped.Certified.Codes.WireParty
import QromOT.Efficiency.Honest.PartyPPT

/-! # X2p: the party activation of the honest machine as a word step

`realL_party` (`Certified/Lowered.lean`) shows that a party activation of the elementary real
machine is `pure (Shape.party C i x st)`. This file computes `Shape.party` on words:

* the request word is the W2b party request `word (partyRequest (batch k) (fields k)) (i, x)`
  (the binary request code at the four-way parameters, so the binary request readers
  `HonestQPTParty.index`, `command`, `argument` apply verbatim);
* the memory word is the X2s memory word `word (memoryCodeX2.code k) st`;
* the output is `(reply word, memory word')`, the order of `Shape.party` and of the handler.

`partyStep k c₀ c₁ q s` mirrors the binary `HonestQPTParty.localParty`; `c₀`, `c₁` are the
corruption bits `decide (0 ∈ C)`, `decide (1 ∈ C)`. A corrupted origin (`i ∈ C`) replies
`none` and keeps the state, exactly as `Shape.party` (the first branch of `Shape.party`).
Every field access is a slot of `StateAux/MemorySlots.lean`.

* `partyStep_lift`: polynomial time inside any polynomial-time program (for X2h);
* `partyStep_exact`: exactness on canonical words;
* `wordStep`, `wordStep_ppt`, `wordStep_exact`: the packaged step over `(k, C, q, s)`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.HonestParty
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice put tag slice_lift put_lift tag_ppt word_some)
open HonestQPTField (branch branch_lift)
open HonestQPTParty (command argument index_exact send_exact choose_exact query_exact)
open QromOT.BatchOT.Grouped.Lattice.Certified (memoryCodeX2 memoryCodeX2_code)
open Wire (fields)
open State (memPairsSlot memChoiceSlot memPhase memPairs memChoice otOutput phase
  uniform_pairs uniform_choice uniform_otOutput)

/-! ## Word pieces -/

/-- The reply `none`: all zeros. -/
def noReply (k : ℕ) : List Bool := List.replicate (partyReply (batch k) (fields k)).width false

/-- `st.pairs.isNone`, read from the presence bit of the `pairs` slot. -/
def openPairs (k : ℕ) (s : List Bool) : Bool :=
  !(branch (slice s (memPairsSlot.off k) (memPairsSlot.field k).width))

/-- `st.choice.isNone`, read from the presence bit of the `choice` slot. -/
def openChoice (k : ℕ) (s : List Bool) : Bool :=
  !(branch (slice s (memChoiceSlot.off k) (memChoiceSlot.field k).width))

/-- Store `some m` in the `pairs` slot, `m` read from the request word. -/
def setPairs (k : ℕ) (q s : List Bool) : List Bool :=
  put s (memPairsSlot.off k) (memPairsSlot.field k).width
    (tag [true] (argument q (pairs (batch k) (fields k)).width) (memPairsSlot.field k).width)

/-- Store `some σ` in the `choice` slot, `σ` read from the request word. -/
def setChoice (k : ℕ) (q s : List Bool) : List Bool :=
  put s (memChoiceSlot.off k) (memChoiceSlot.field k).width
    (tag [true] (argument q (choice (batch k)).width) (memChoiceSlot.field k).width)

/-- The phase word of the memory. -/
def phaseWord (k : ℕ) (s : List Bool) : List Bool :=
  slice s (memPhase.off k) (memPhase.field k).width

/-- `some v` if the phase is `done v`, else `none`. -/
def pollResult (k : ℕ) (s : List Bool) : List Bool :=
  if slice (phaseWord k s) 0 2 = tagWord (3 : Fin 4) then
    tag [true] (slice (phaseWord k s) 2 (otOutput k).width) (partyReply (batch k) (fields k)).width
  else noReply k

/-- **The party activation on words** (`c₀ = decide (0 ∈ C)`, `c₁ = decide (1 ∈ C)`). -/
def partyStep (k : ℕ) (c₀ c₁ : Bool) (q s : List Bool) : List Bool × List Bool :=
  if HonestQPTParty.index q then
    if c₁ then (noReply k, s)
    else if decide (command q = [true,false]) && openChoice k s then (noReply k, setChoice k q s)
    else if command q = [false,true] then (pollResult k s, s)
    else (noReply k, s)
  else
    if c₀ then (noReply k, s)
    else if decide (command q = [false,false]) && openPairs k s then (noReply k, setPairs k q s)
    else (noReply k, s)

/-! ## Exactness -/

theorem noReply_exact (k : ℕ) : noReply k = word (partyReply (batch k) (fields k)) none :=
  HonestQPTParty.noReply_exact (fields k)

private theorem branch_option {X : Type} (c : BitCode X) (x : Option X) :
    branch (word (option c) x) = x.isSome :=
  HonestQPTFrame.isSomeWord c x

theorem openPairs_exact (k : ℕ) (st : (shape k).Memory) :
    openPairs k (word (memoryCodeX2.code k) st) = st.pairs.isNone := by
  rw [openPairs, memoryCodeX2_code, memPairsSlot.slice_word]
  change (!(branch (word (option (pairs (batch k) (fields k))) st.pairs))) = _
  rw [branch_option]
  cases st.pairs <;> rfl

theorem openChoice_exact (k : ℕ) (st : (shape k).Memory) :
    openChoice k (word (memoryCodeX2.code k) st) = st.choice.isNone := by
  rw [openChoice, memoryCodeX2_code, memChoiceSlot.slice_word]
  change (!(branch (word (option (choice (batch k))) st.choice))) = _
  rw [branch_option]
  cases st.choice <;> rfl

theorem setPairs_exact (k : ℕ) (i : Fin 2) (m : (batch k).Pairs) (st : (shape k).Memory) :
    setPairs k (word (partyRequest (batch k) (fields k)) (i, .send m))
        (word (memoryCodeX2.code k) st) =
      word (memoryCodeX2.code k) {st with pairs := some m} := by
  rw [setPairs, (send_exact (fields k) i m).2, memoryCodeX2_code]
  have h : tag [true] (word (pairs (batch k) (fields k)) m) (memPairsSlot.field k).width =
      word (memPairsSlot.field k) (some m) :=
    (word_some (pairs (batch k) (fields k)) m).symm
  rw [h]
  exact memPairsSlot.put_word k st (some m)

theorem setChoice_exact (k : ℕ) (i : Fin 2) (σ : (batch k).Choice) (st : (shape k).Memory) :
    setChoice k (word (partyRequest (batch k) (fields k)) (i, .choose σ))
        (word (memoryCodeX2.code k) st) =
      word (memoryCodeX2.code k) {st with choice := some σ} := by
  rw [setChoice, (choose_exact (fields k) i σ).2, memoryCodeX2_code]
  have h : tag [true] (word (choice (batch k)) σ) (memChoiceSlot.field k).width =
      word (memChoiceSlot.field k) (some σ) :=
    (word_some (choice (batch k)) σ).symm
  rw [h]
  exact memChoiceSlot.put_word k st (some σ)

theorem phaseWord_exact (k : ℕ) (st : (shape k).Memory) :
    phaseWord k (word (memoryCodeX2.code k) st) = word (phase k) st.phase := by
  rw [phaseWord, memoryCodeX2_code]
  exact memPhase.slice_word k st

theorem pollResult_exact (k : ℕ) (st : (shape k).Memory) :
    pollResult k (word (memoryCodeX2.code k) st) =
      word (partyReply (batch k) (fields k))
        (match st.phase with | .done v => some v | _ => none) := by
  rw [pollResult, phaseWord_exact, State.phase_tag]
  generalize st.phase = p
  cases p with
  | start =>
    have h : State.phaseIndex (Phase.start : Phase (batch k)) = 0 := rfl
    rw [h, ite_eq_right (by decide), noReply_exact]
  | checking d =>
    have h : State.phaseIndex (Phase.checking d : Phase (batch k)) = 1 := rfl
    rw [h, ite_eq_right (by decide), noReply_exact]
  | waiting x =>
    have h : State.phaseIndex (Phase.waiting x : Phase (batch k)) = 2 := rfl
    rw [h, ite_eq_right (by decide), noReply_exact]
  | done v =>
    have h : State.phaseIndex (Phase.done v : Phase (batch k)) = 3 := rfl
    rw [h, ite_eq_left rfl]
    have h := State.phase_payload k (.done v)
    change slice (word (phase k) (.done v)) 2 (otOutput k).width = word (otOutput k) v at h
    rw [h]
    change _ = word (partyReply (batch k) (fields k)) (some v)
    unfold partyReply
    rw [word_some]
    rfl

/-- A corrupted origin: `Shape.party` replies `none` and keeps the state. -/
theorem party_corrupted {k : ℕ} {C : Finset (Fin 2)} {i : Fin 2} (h : i ∈ C)
    (x : BatchInput (batch k)) (st : (shape k).Memory) :
    Shape.party C i x st = (none, st) := by
  simp [Shape.party, h]

private theorem tags_ne :
    decide ([true,false] = [false,false]) = false ∧ decide ([false,true] = [false,false]) = false ∧
    decide ([false,false] = [true,false]) = false ∧ decide ([false,true] = [true,false]) = false ∧
    decide ([true,false] = [true,false]) = true ∧ decide ([false,false] = [false,false]) = true ∧
    ¬([false,false] : List Bool) = [false,true] ∧ ¬([true,false] : List Bool) = [false,true] ∧
    ¬(0 : Fin 2) = 1 ∧ ¬(1 : Fin 2) = 0 := by
  decide

/-- The sender origin `i = 0`. -/
theorem partyStep_exact_zero (k : ℕ) (C : Finset (Fin 2)) (x : BatchInput (batch k))
    (st : (shape k).Memory) :
    partyStep k (decide (0 ∈ C)) (decide (1 ∈ C))
        (word (partyRequest (batch k) (fields k)) (0, x)) (word (memoryCodeX2.code k) st) =
      (word (partyReply (batch k) (fields k)) (Shape.party C 0 x st).1,
        word (memoryCodeX2.code k) (Shape.party C 0 x st).2) := by
  obtain ⟨h1, h2, -, -, -, h6, -, -, h01, -⟩ := tags_ne
  unfold partyStep
  rw [index_exact, show decide ((0 : Fin 2) = 1) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hc : (0 : Fin 2) ∈ C
  · rw [party_corrupted hc, decide_eq_true hc, ite_eq_left rfl, noReply_exact]
  · rw [decide_eq_false hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | send m =>
      rw [(send_exact (fields k) 0 m).1, openPairs_exact, h6, Bool.true_and]
      by_cases hp : st.pairs.isNone = true
      · simp only [hp, ↓reduceIte, Shape.party, hc, true_and]
        rw [setPairs_exact, noReply_exact]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Shape.party, hc, and_false]
        rw [noReply_exact]
    | choose σ =>
      rw [(choose_exact (fields k) 0 σ).1, h1, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, Shape.party, hc, h01, false_and]
      rw [noReply_exact]
    | query =>
      rw [query_exact, h2, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, Shape.party, hc]
      rw [noReply_exact]

/-- The receiver origin `i = 1`. -/
theorem partyStep_exact_one (k : ℕ) (C : Finset (Fin 2)) (x : BatchInput (batch k))
    (st : (shape k).Memory) :
    partyStep k (decide (0 ∈ C)) (decide (1 ∈ C))
        (word (partyRequest (batch k) (fields k)) (1, x)) (word (memoryCodeX2.code k) st) =
      (word (partyReply (batch k) (fields k)) (Shape.party C 1 x st).1,
        word (memoryCodeX2.code k) (Shape.party C 1 x st).2) := by
  obtain ⟨-, -, h3, h4, h5, -, h7, h9, -, h10⟩ := tags_ne
  unfold partyStep
  rw [index_exact, show decide ((1 : Fin 2) = 1) = true from rfl]
  simp only [↓reduceIte]
  by_cases hc : (1 : Fin 2) ∈ C
  · rw [party_corrupted hc, decide_eq_true hc, ite_eq_left rfl, noReply_exact]
  · rw [decide_eq_false hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | send m =>
      rw [(send_exact (fields k) 1 m).1, h3, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, h7, Shape.party, hc, h10, false_and]
      rw [noReply_exact]
    | choose σ =>
      rw [(choose_exact (fields k) 1 σ).1, openChoice_exact, h5, Bool.true_and]
      by_cases hp : st.choice.isNone = true
      · simp only [hp, ↓reduceIte, Shape.party, hc, true_and]
        rw [setChoice_exact, noReply_exact]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Shape.party, hc, and_false, h9]
        rw [noReply_exact]
    | query =>
      rw [query_exact, h4, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pollResult_exact]
      simp only [Shape.party, hc, ↓reduceIte]
      cases st.phase <;> rfl

/-- **Exactness**: on the canonical request and memory words, `partyStep` is `Shape.party`. -/
theorem partyStep_exact (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput (batch k))
    (st : (shape k).Memory) :
    partyStep k (decide (0 ∈ C)) (decide (1 ∈ C))
        (word (partyRequest (batch k) (fields k)) (i, x)) (word (memoryCodeX2.code k) st) =
      (word (partyReply (batch k) (fields k)) (Shape.party C i x st).1,
        word (memoryCodeX2.code k) (Shape.party C i x st).2) := by
  fin_cases i
  · exact partyStep_exact_zero k C x st
  · exact partyStep_exact_one k C x st

/-! ## Polynomial time -/

section Lift
variable {α : Type} {input : α ↪ List Bool} {κ : α → ℕ} {q s : α → List Bool}

theorem noReply_lift (hk : ComputableInPolyTime κ input encUnary) :
    ComputableInPolyTime (fun a => noReply (κ a)) input encBits :=
  (bitsReplicate false).comp (Wire.width_partyReply.comp hk)

/-- **Polynomial time** of the party activation inside any polynomial-time program. -/
theorem partyStep_lift (hk : ComputableInPolyTime κ input encUnary)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits)
    {c₀ c₁ : α → Bool} (hc₀ : ComputableInPolyTime c₀ input encBool)
    (hc₁ : ComputableInPolyTime c₁ input encBool) :
    ComputableInPolyTime (fun a => partyStep (κ a) (c₀ a) (c₁ a) (q a) (s a))
      input (encProd encBits encBits) := by
  have hi := branch_lift hq
  have hcmd := slice_lift hq (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have htest (xs : List Bool) := decide_eq' hcmd (ComputableInPolyTime.const xs)
  have hz := noReply_lift hk
  -- the `choice` slot
  have hcOff := memChoiceSlot.off_ppt.comp hk
  have hcW := memChoiceSlot.width.comp hk
  have hopenC := bool_not.comp (branch_lift (slice_lift hs hcOff hcW))
  have hsetC := put_lift hs (tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) (uniform_choice.width.comp hk)) hcW) hcOff hcW
  -- the `pairs` slot
  have hpOff := memPairsSlot.off_ppt.comp hk
  have hpW := memPairsSlot.width.comp hk
  have hopenP := bool_not.comp (branch_lift (slice_lift hs hpOff hpW))
  have hsetP := put_lift hs (tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) (uniform_pairs.width.comp hk)) hpW) hpOff hpW
  -- the `phase` slot
  have hph := slice_lift hs (memPhase.off_ppt.comp hk) (memPhase.width.comp hk)
  have hdone := decide_eq' (slice_lift hph (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const (tagWord (3 : Fin 4)))
  have hres := tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hph (ComputableInPolyTime.const 2) (uniform_otOutput.width.comp hk))
    (Wire.width_partyReply.comp hk)
  have hpoll := ComputableInPolyTime.ite hdone hres hz
  have hrec := ComputableInPolyTime.ite hc₁ (hz.prod hs)
    (ComputableInPolyTime.ite ((htest [true,false]).bool_and' hopenC) (hz.prod hsetC)
      (ComputableInPolyTime.ite (htest [false,true]) (hpoll.prod hs) (hz.prod hs)))
  have hsend := ComputableInPolyTime.ite hc₀ (hz.prod hs)
    (ComputableInPolyTime.ite ((htest [false,false]).bool_and' hopenP) (hz.prod hsetP)
      (hz.prod hs))
  refine (ComputableInPolyTime.ite hi hrec hsend).of_enc_eq ?_
  intro a
  apply congrArg (encProd encBits encBits)
  simp only [partyStep, HonestQPTParty.index, command, openChoice, openPairs, setChoice, setPairs,
    pollResult, phaseWord, argument, Function.comp_apply, decide_eq_true_eq]
  rfl

end Lift

/-! ## The packaged word step -/

/-- Input of the party step: `(k, C, request word, memory word)`. -/
abbrev Input := ℕ × Finset (Fin 2) × List Bool × List Bool

/-- Its encoding. -/
abbrev inputEnc : Input ↪ List Bool :=
  encProd encUnary (encProd (encFinite (Finset (Fin 2))) (encProd encBits encBits))

/-- **The party activation as one word step** over `(k, C, request word, memory word)`, with
output `(reply word, memory word')`. -/
def wordStep (x : Input) : List Bool × List Bool :=
  partyStep x.1 (decide (0 ∈ x.2.1)) (decide (1 ∈ x.2.1)) x.2.2.1 x.2.2.2

theorem wordStep_ppt : ComputableInPolyTime wordStep inputEnc (encProd encBits encBits) := by
  have hk : ComputableInPolyTime (fun x : Input => x.1) inputEnc encUnary :=
    ComputableInPolyTime.fst _ _
  have hrest : ComputableInPolyTime (fun x : Input => x.2) inputEnc
      (encProd (encFinite (Finset (Fin 2))) (encProd encBits encBits)) :=
    ComputableInPolyTime.snd _ _
  have hC : ComputableInPolyTime (fun x : Input => x.2.1) inputEnc
      (encFinite (Finset (Fin 2))) := (ComputableInPolyTime.fst _ _).comp hrest
  have hw : ComputableInPolyTime (fun x : Input => x.2.2) inputEnc (encProd encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp hrest
  have hq : ComputableInPolyTime (fun x : Input => x.2.2.1) inputEnc encBits :=
    (ComputableInPolyTime.fst _ _).comp hw
  have hs : ComputableInPolyTime (fun x : Input => x.2.2.2) inputEnc encBits :=
    (ComputableInPolyTime.snd _ _).comp hw
  have hm (i : Fin 2) : ComputableInPolyTime (fun x : Input => decide (i ∈ x.2.1)) inputEnc
      encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (i ∈ C))).comp hC
  exact partyStep_lift hk hq hs (hm 0) (hm 1)

/-- **Exactness of the packaged step** on canonical words. -/
theorem wordStep_exact (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput (batch k))
    (st : (shape k).Memory) :
    wordStep (k, C, word (partyRequest (batch k) (fields k)) (i, x),
        word (memoryCodeX2.code k) st) =
      (word (partyReply (batch k) (fields k)) (Shape.party C i x st).1,
        word (memoryCodeX2.code k) (Shape.party C i x st).2) :=
  partyStep_exact k C i x st

end QromOT.BatchOT.Grouped.Lattice.FourWay.HonestParty
