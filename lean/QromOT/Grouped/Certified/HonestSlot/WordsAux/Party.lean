import QromOT.Grouped.Certified.HonestSlot.WordsAux.Clock
import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Family
import QromOT.Grouped.Certified.Honest.Party
import QromOT.Efficiency.Reduction.Codec.WarmArithmetic

/-! # X5w (party): the party step of the honest-slot machine on the live word

The live word `word (liveCode k) (toLive st)` is `sender ++ first ++ receiver ++ clock ++ lazy`
(fixed widths). A party activation (`classical_party`) changes the clock only: in flat form
(`Clock.lean`) it keeps the tag and fills the empty pairs (sender `send`) or the empty choice
(receiver `choose`); a receiver `query` on a `done` clock replies the selected outputs.

* `liveClock`, `liveLazy`, `liveSet`: the clock and lazy slots of a live word
  (`liveClock_word`, `liveLazy_word`, `liveSet_word`);
* `pmW`, `pbW`, `prW`: the new pairs, the new choice and the reply on words
  (`pmW_exact`, `pbW_exact`, `prW_exact`);
* **`partyW`** (`partyW_ppt`, **`partyW_exact`**): the party step on the normalized request word
  and the live word;
* **`honest_party_words`**: the `party` field of `StepWords`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice slice_lift)
open HonestQPTParty (command argument)
open Wire (fields)
open PublicRun (Clock)
open HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The live word -/

/-- Offset of the clock in a live word. -/
def offC (k : ℕ) : ℕ := (State.sender k).width + (Wire.first k).width + (State.receiver k).width

/-- Offset of the lazy cache in a live word. -/
def offZ (k : ℕ) : ℕ := offC k + (clockCode k).width

/-- The clock slot of a live word. -/
def liveClock (k : ℕ) (lw : List Bool) : List Bool := slice lw (offC k) (clockCode k).width

/-- The lazy slot of a live word. -/
def liveLazy (k : ℕ) (lw : List Bool) : List Bool := lw.drop (offZ k)

/-- Replace the clock and lazy slots of a live word. -/
def liveSet (k : ℕ) (lw cw zw : List Bool) : List Bool := lw.take (offC k) ++ (cw ++ zw)

theorem offC_ppt : ComputableInPolyTime offC encUnary encUnary :=
  unary_add' (unary_add' State.width_sender Wire.width_first) State.width_receiver

theorem offZ_ppt : ComputableInPolyTime offZ encUnary encUnary :=
  unary_add' offC_ppt uniform_clockCode.width

theorem live_split {k : ℕ} (l : Live k) :
    word (liveCode k) l = (word (State.sender k) l.1 ++ word (Wire.first k) l.2.1 ++
      word (State.receiver k) l.2.2.1) ++ (word (clockCode k) l.2.2.2.1 ++
        word (lazyCode k) l.2.2.2.2) := by
  rw [liveCode, word_prod, word_prod, word_prod, word_prod]
  simp only [List.append_assoc]

theorem length_pre {k : ℕ} (l : Live k) :
    (word (State.sender k) l.1 ++ word (Wire.first k) l.2.1 ++
      word (State.receiver k) l.2.2.1).length = offC k := by
  simp only [List.length_append, length_word, offC]

theorem liveClock_word {k : ℕ} (l : Live k) :
    liveClock k (word (liveCode k) l) = word (clockCode k) l.2.2.2.1 := by
  rw [liveClock, live_split, ← length_pre l, ← length_word (clockCode k) l.2.2.2.1]
  exact slice_mid _ _ _ _ rfl

theorem liveLazy_word {k : ℕ} (l : Live k) :
    liveLazy k (word (liveCode k) l) = word (lazyCode k) l.2.2.2.2 := by
  rw [liveLazy, live_split, offZ, ← length_pre l, ← length_word (clockCode k) l.2.2.2.1,
    ← List.length_append, ← List.append_assoc, List.drop_left]

theorem liveSet_word {k : ℕ} (l : Live k) (c : Clock (batch k)) (z : Lazy.Cache (shape k)) :
    liveSet k (word (liveCode k) l) (word (clockCode k) c) (word (lazyCode k) z) =
      word (liveCode k) (l.1, l.2.1, l.2.2.1, c, z) := by
  rw [liveSet, live_split, live_split, ← length_pre l, List.take_left]

section LiveLift
variable {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} (hk : ComputableInPolyTime κ enc encUnary)
include hk

theorem liveClock_ppt {lw : X → List Bool} (hl : ComputableInPolyTime lw enc encBits) :
    ComputableInPolyTime (fun x => liveClock (κ x) (lw x)) enc encBits :=
  slice_lift hl (offC_ppt.comp hk) (uniform_clockCode.width.comp hk)

theorem liveLazy_ppt {lw : X → List Bool} (hl : ComputableInPolyTime lw enc encBits) :
    ComputableInPolyTime (fun x => liveLazy (κ x) (lw x)) enc encBits :=
  bitsDropWithInput hl (offZ_ppt.comp hk)

theorem liveSet_ppt {lw cw zw : X → List Bool} (hl : ComputableInPolyTime lw enc encBits)
    (hc : ComputableInPolyTime cw enc encBits) (hz : ComputableInPolyTime zw enc encBits) :
    ComputableInPolyTime (fun x => liveSet (κ x) (lw x) (cw x) (zw x)) enc encBits :=
  bitsAppend (bitsTakeWithInput hl (offC_ppt.comp hk)) (bitsAppend hc hz)

end LiveLift

/-! ### The flat form of a party step -/

section Typed
variable {k : ℕ}

theorem ideal_M (x : Clock (batch k)) : x.ideal.senderMsgs = cM x := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem ideal_B (x : Clock (batch k)) : x.ideal.receiverChoice = cB x := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- A party step keeps the tag and stores the new pairs and choice. -/
theorem party_flat (j : Fin 2) (u : BatchInput (batch k)) (x : Clock (batch k)) :
    ctag (PublicRun.accept (inputStep j u x.ideal).2 x) = ctag x ∧
      cM (PublicRun.accept (inputStep j u x.ideal).2 x) = (inputStep j u x.ideal).2.senderMsgs ∧
      cB (PublicRun.accept (inputStep j u x.ideal).2 x) =
        (inputStep j u x.ideal).2.receiverChoice := by
  rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    fin_cases j <;> cases u <;> exact ⟨rfl, rfl, rfl⟩

/-- The receiver output of the ideal state of a clock. -/
theorem receiverOutput_ideal (x : Clock (batch k)) :
    x.ideal.receiverOutput = match x with
      | .done m b => some (.delivered (select m b))
      | _ => none := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

end Typed

/-! ### The party step on words -/

/-- The new pairs option word. -/
def pmW (k : ℕ) (q mo : List Bool) : List Bool :=
  if (!HonestQPTParty.index q && decide (command q = [false, false]) && !mo.headD false) then
    true :: argument q (pW k)
  else mo

/-- The new choice option word. -/
def pbW (k : ℕ) (q bo : List Bool) : List Bool :=
  if (HonestQPTParty.index q && decide (command q = [true, false]) && !bo.headD false) then
    true :: argument q (cW k)
  else bo

/-- The reply word. -/
def prW (k : ℕ) (q t mo bo : List Bool) : List Bool :=
  if (HonestQPTParty.index q && decide (command q = [false, true]) &&
      decide (t = tagWord (5 : Fin 6))) then
    true :: true :: CertifiedFixedCodec.warmSelectWord (batch k) (fields k) (mo.drop 1) (bo.drop 1)
  else HonestParty.noReply k

private theorem some_word {X : Type} (c : BitCode X) (x : X) :
    word (option c) (some x) = true :: word c x := NetworkAux.opt_some c x

private theorem head_opt {X : Type} (c : BitCode X) (x : Option X) :
    (word (option c) x).headD false = x.isSome := NetworkAux.opt_head c x

private theorem idx0 {k : ℕ} (u : BatchInput (batch k)) :
    HonestQPTParty.index (word (partyRequest (batch k) (fields k)) (0, u)) = false :=
  HonestQPTParty.index_exact (fields k) 0 u

private theorem idx1 {k : ℕ} (u : BatchInput (batch k)) :
    HonestQPTParty.index (word (partyRequest (batch k) (fields k)) (1, u)) = true :=
  HonestQPTParty.index_exact (fields k) 1 u

theorem pmW_exact {k : ℕ} (j : Fin 2) (u : BatchInput (batch k)) (x : Clock (batch k)) :
    pmW k (word (partyRequest (batch k) (fields k)) (j, u)) (word (State.memPairs k) (cM x)) =
      word (State.memPairs k) (inputStep j u x.ideal).2.senderMsgs := by
  unfold pmW
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    simp only [idx0]
    cases u with
    | send m =>
      obtain ⟨hc, ha⟩ := HonestQPTParty.send_exact (fields k) 0 m
      have ha' : argument (word (partyRequest (batch k) (fields k)) (0, BatchInput.send m)) (pW k)
          = word (pairs (batch k) (fields k)) m := ha
      simp only [hc, ha', State.memPairs, head_opt, ideal_M]
      cases h : cM x with
      | none => simp [inputStep, h, some_word, ideal_M]
      | some m' => simp [inputStep, h, ideal_M]
    | choose σ =>
      simp only [(HonestQPTParty.choose_exact (fields k) 0 σ).1]
      simp [inputStep, ideal_M]
    | query =>
      simp only [HonestQPTParty.query_exact]
      simp [inputStep, ideal_M]
  · simp only [Fin.mk_one, Fin.isValue]
    simp only [idx1]
    cases u <;> simp [inputStep, ideal_M] <;> split <;> simp [ideal_M]

theorem pbW_exact {k : ℕ} (j : Fin 2) (u : BatchInput (batch k)) (x : Clock (batch k)) :
    pbW k (word (partyRequest (batch k) (fields k)) (j, u)) (word (State.memChoice k) (cB x)) =
      word (State.memChoice k) (inputStep j u x.ideal).2.receiverChoice := by
  unfold pbW
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    simp only [idx0]
    cases u <;> simp [inputStep, ideal_B] <;> split <;> simp [ideal_B]
  · simp only [Fin.mk_one, Fin.isValue]
    simp only [idx1]
    cases u with
    | choose σ =>
      obtain ⟨hc, ha⟩ := HonestQPTParty.choose_exact (fields k) 1 σ
      have ha' : argument (word (partyRequest (batch k) (fields k)) (1, BatchInput.choose σ)) (cW k)
          = word (choice (batch k)) σ := ha
      simp only [hc, ha', State.memChoice, head_opt, ideal_B]
      cases h : cB x with
      | none => simp [inputStep, h, some_word, ideal_B]
      | some m' => simp [inputStep, h, ideal_B]
    | send m =>
      simp only [(HonestQPTParty.send_exact (fields k) 1 m).1]
      simp [inputStep, ideal_B]
    | query =>
      simp only [HonestQPTParty.query_exact]
      simp [inputStep, ideal_B]

theorem prW_exact {k : ℕ} (j : Fin 2) (u : BatchInput (batch k)) (x : Clock (batch k)) :
    prW k (word (partyRequest (batch k) (fields k)) (j, u)) (tagWord (ctag x))
        (word (State.memPairs k) (cM x)) (word (State.memChoice k) (cB x)) =
      word (partyReply (batch k) (fields k)) (inputStep j u x.ideal).1 := by
  unfold prW
  have hno : HonestParty.noReply k = word (partyReply (batch k) (fields k)) none :=
    HonestParty.noReply_exact k
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    simp only [idx0]
    cases u <;> simp [inputStep, hno] <;> split <;> rfl
  · simp only [Fin.mk_one, Fin.isValue]
    simp only [idx1]
    cases u with
    | query =>
      simp only [HonestQPTParty.query_exact]
      have hq : inputStep (1 : Fin 2) (BatchInput.query : BatchInput (batch k)) x.ideal =
          (x.ideal.receiverOutput, x.ideal) := rfl
      rw [hq, receiverOutput_ideal]
      rcases x with ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | ⟨m, b⟩
      · simp only [ctag, tagWord_eq6]; simp [hno]
      · simp only [ctag, tagWord_eq6]; simp [hno]
      · simp only [ctag, tagWord_eq6]; simp [hno]
      · simp only [ctag, tagWord_eq6]; simp [hno]
      · simp only [ctag, tagWord_eq6]; simp [hno]
      · simp only [ctag, cM, cB, State.memPairs, State.memChoice, some_word, decide_true,
          Bool.and_self, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
        rw [CertifiedFixedCodec.warmSelectWord_exact, State.partyReply_some,
          NetworkAux.otOutput_delivered]
    | send m =>
      simp only [(HonestQPTParty.send_exact (fields k) 1 m).1]
      simp [inputStep, hno]
    | choose σ =>
      simp only [(HonestQPTParty.choose_exact (fields k) 1 σ).1]
      simp [inputStep, hno]
      split <;> rfl

/-- **The party step on words**: the normalized request word `q` and the live word `lw`. -/
def partyW (k : ℕ) (q lw : List Bool) : List Bool × List Bool :=
  (prW k q (clkTagW (liveClock k lw)) (clkMW k (liveClock k lw)) (clkBW k (liveClock k lw)),
    liveSet k lw (clkMake (clkTagW (liveClock k lw)) (pmW k q (clkMW k (liveClock k lw)))
      (pbW k q (clkBW k (liveClock k lw)))) (liveLazy k lw))

/-- **Exactness of the party step.** -/
theorem partyW_exact {k : ℕ} (j : Fin 2) (u : BatchInput (batch k)) (st : HonestState Sid k)
    (fake : Bool) :
    partyW k (word (partyRequest (batch k) (fields k)) (j, u)) (word (liveCode k) (toLive st)) =
      (word (partyReply (batch k) (fields k)) (st.classical fake (.inl (j, u))).1,
        word (liveCode k) (toLive (st.classical fake (.inl (j, u))).2)) := by
  rw [HonestState.classical_party]
  obtain ⟨ht, hm, hb⟩ := party_flat j u st.clock
  have hc : liveClock k (word (liveCode k) (toLive st)) = word (clockCode k) st.clock :=
    liveClock_word (toLive st)
  have hz : liveLazy k (word (liveCode k) (toLive st)) = word (lazyCode k) st.lazy :=
    liveLazy_word (toLive st)
  simp only [partyW, hc, hz, clkTagW_word, clkMW_word, clkBW_word, pmW_exact, pbW_exact,
    prW_exact]
  refine Prod.ext rfl ?_
  change _ = word (liveCode k) (st.sender, st.first, st.receiver,
    PublicRun.accept (inputStep j u st.clock.ideal).2 st.clock, st.lazy)
  rw [← ht, ← hm, ← hb, ← clock_word]
  exact liveSet_word (toLive st) _ st.lazy

/-! ### Polynomial time -/

section Lift
variable {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} (hk : ComputableInPolyTime κ enc encUnary)
include hk

theorem select_ppt {mw cw : X → List Bool} (hm : ComputableInPolyTime mw enc encBits)
    (hc : ComputableInPolyTime cw enc encBits) :
    ComputableInPolyTime (fun x => CertifiedFixedCodec.warmSelectWord (batch (κ x)) (fields (κ x))
      (mw x) (cw x)) enc encBits := by
  have p := fst enc encUnary
  have j := snd enc encUnary
  have hw := Wire.width_plain.comp (hk.comp p)
  have hpair := unary_mul' (const 2) hw
  have hb := HonestQPTField.branch_lift (slice_lift (hc.comp p) j (const 1))
  have hp := slice_lift (hm.comp p) (unary_mul' j hpair) hpair
  have hsel := slice_lift hp (hb.ite hw (const 0)) hw
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (Wire.n_count.comp hk)) hsel)

theorem pmW_ppt {q mo : X → List Bool} (hq : ComputableInPolyTime q enc encBits)
    (hm : ComputableInPolyTime mo enc encBits) :
    ComputableInPolyTime (fun x => pmW (κ x) (q x) (mo x)) enc encBits := by
  have hi : ComputableInPolyTime (fun x => (q x).headD false) enc encBool := (headD false).comp hq
  have hcmd := slice_lift hq (const 1) (const 2)
  have hh : ComputableInPolyTime (fun x => (mo x).headD false) enc encBool := (headD false).comp hm
  exact (((bool_not.comp hi).bool_and' (decide_eq' hcmd (const _))).bool_and'
    (bool_not.comp hh)).ite (bitsCons (const true) (slice_lift hq (const 3) (pW_ppt.comp hk))) hm

theorem pbW_ppt {q bo : X → List Bool} (hq : ComputableInPolyTime q enc encBits)
    (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => pbW (κ x) (q x) (bo x)) enc encBits := by
  have hi : ComputableInPolyTime (fun x => (q x).headD false) enc encBool := (headD false).comp hq
  have hcmd := slice_lift hq (const 1) (const 2)
  have hh : ComputableInPolyTime (fun x => (bo x).headD false) enc encBool := (headD false).comp hb
  exact ((hi.bool_and' (decide_eq' hcmd (const _))).bool_and'
    (bool_not.comp hh)).ite (bitsCons (const true) (slice_lift hq (const 3) (cW_ppt.comp hk))) hb

theorem prW_ppt {q t mo bo : X → List Bool} (hq : ComputableInPolyTime q enc encBits)
    (ht : ComputableInPolyTime t enc encBits) (hm : ComputableInPolyTime mo enc encBits)
    (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => prW (κ x) (q x) (t x) (mo x) (bo x)) enc encBits := by
  have hi : ComputableInPolyTime (fun x => (q x).headD false) enc encBool := (headD false).comp hq
  have hcmd := slice_lift hq (const 1) (const 2)
  have hsel := select_ppt hk (bitsDropWithInput hm (const 1)) (bitsDropWithInput hb (const 1))
  exact ((hi.bool_and' (decide_eq' hcmd (const _))).bool_and' (decide_eq' ht (const _))).ite
    (bitsCons (const true) (bitsCons (const true) hsel)) (HonestParty.noReply_lift hk)

theorem partyW_ppt {q lw : X → List Bool} (hq : ComputableInPolyTime q enc encBits)
    (hl : ComputableInPolyTime lw enc encBits) :
    ComputableInPolyTime (fun x => partyW (κ x) (q x) (lw x)) enc (encProd encBits encBits) := by
  have hc := liveClock_ppt hk hl
  have ht := clkTagW_ppt hc
  have hm := clkMW_ppt hk hc
  have hb := clkBW_ppt hk hc
  exact (prW_ppt hk hq ht hm hb).prod (liveSet_ppt hk hl
    (clkMake_ppt ht (pmW_ppt hk hq hm) (pbW_ppt hk hq hb)) (liveLazy_ppt hk hl))

end Lift

/-! ### The `party` field -/

/-- The normalized request word. -/
def reqNorm (k : ℕ) (r : List Bool) : List Bool :=
  word (partyRequest (batch k) (fields k)) (partyQuery k r)

theorem reqNorm_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => reqNorm x.1 x.2)
    (encProd encUnary encBits) encBits :=
  (Wire.party_norm.request.comp' (g := fun x : ℕ × List Bool => (x.1, ((), x.2)))
    ((fst _ _).prod ((const ()).prod (snd _ _)))).of_enc_eq fun _ => rfl

variable (Sid) in
/-- **X5w: the `party` field of `StepWords`.** -/
theorem honest_party_words (fake : Bool) :
    ∃ f : ℕ × List Bool × List Bool → List Bool × List Bool,
      ComputableInPolyTime f (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) ∧
      ∀ k r (st : HonestState Sid k), f (k, r, word (liveCode k) (toLive st)) =
        (word (partyReply (batch k) (fields k)) (st.classical fake (.inl (partyQuery k r))).1,
          word (liveCode k) (toLive (st.classical fake (.inl (partyQuery k r))).2)) := by
  refine ⟨fun x => partyW x.1 (reqNorm x.1 x.2.1) x.2.2, ?_, fun k r st => ?_⟩
  · have hk := fst encUnary (encProd encBits encBits)
    have hr := reqNorm_ppt.comp' (g := fun x : ℕ × List Bool × List Bool => (x.1, x.2.1))
      (hk.prod (snd _ _).fst')
    exact partyW_ppt hk hr (snd _ _).snd'
  · exact partyW_exact (partyQuery k r).1 (partyQuery k r).2 st fake

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
