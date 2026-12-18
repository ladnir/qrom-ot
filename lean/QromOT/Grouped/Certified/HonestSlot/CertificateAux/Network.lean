import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Branches

/-! # X5m2 (classical branches): the party and network activations

The classical step of the honest machine (`HonestState.classical`, W8's lazy step) changes only the
live data (clock and lazy cache); it reads the table only through the reply and the one payload a
network activation may show (`classical_network`, `answerWith`). On words:

* **`StepWords Sid fake`** (explicit hypothesis, not yet landed): the live step is a uniform
  polynomial-time word map.
  - `party`: a word map `f (k, request, live word) = (reply word, live word')` exact on code words
    (`classical_party` reads only the clock);
  - `net`: a word map `pay` choosing the payload index `(M, δ, u)` from the schedule word, the live
    word and the reply word, and a word map `fin` from those and the payload word to the reply and
    live words of the network step, exact on code words. `answerWith` reads the payload at one
    index only (`.last σ M` on an empty payload cache), whence the single payload word.
* `party_ppt`: the party branch, by `party` and the normalized static and cache words.
* `net_ppt`: the routed network subcase: X1p2b's reply program at the reply index of the decoded
  state, then X1p4's payload program at the index chosen by `pay`, then `fin` (`reply_word`,
  `payload_word`, `IsOraclePPTOn.congr`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply pairs flight5 flight6)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The live step -/

section Live
variable (fake : Bool) {k : ℕ}

/-- The network answer of a state at a schedule (`classical_network`). -/
def ansOf (st : HonestState Sid k) (q : (shape k).Schedule) :
    Option (shape k).Message × Lazy.Cache (shape k) :=
  answerWith st.sender st.first st.receiver.choice st.receiver.matrix fake st.replyVal st.payVal
    (Lazy.ask q st.clock) st.lazy

/-- The live data after a network step. -/
def liveAfter (st : HonestState Sid k) (q : (shape k).Schedule) : Live k :=
  (st.sender, st.first, st.receiver, Lazy.tick q st.clock, (ansOf fake st q).2)

end Live

/-- The code words of a payload index `(M, δ, u)`. -/
def payWords (k : ℕ) (a : (batch k).Pairs × (batch k).L × Correction (batch k)) :
    List Bool × List Bool × List Bool :=
  (word (pairs (batch k) (Wire.fields k)) a.1, word (bitsCode (label k)) a.2.1,
    word (flight5 (batch k) (Wire.fields k)) a.2.2)

variable (Sid) in
/-- **The live step on words** (explicit hypothesis; see the module docstring). -/
structure StepWords (fake : Bool) : Prop where
  /-- The party step on the request word and the live word. -/
  party : ∃ f : ℕ × List Bool × List Bool → List Bool × List Bool,
    ComputableInPolyTime f (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) ∧
    ∀ k r (st : HonestState Sid k), f (k, r, word (liveCode k) (toLive st)) =
      (word (partyReply (batch k) (Wire.fields k)) (st.classical fake (.inl (partyQuery k r))).1,
        word (liveCode k) (toLive (st.classical fake (.inl (partyQuery k r))).2))
  /-- The network step on the schedule word, the live word, the reply word and the one payload
  word, whose index is chosen by `pay`. -/
  net : ∃ (pay : (k : ℕ) → List Bool → List Bool → List Bool →
      (batch k).Pairs × (batch k).L × Correction (batch k))
      (fin : ℕ × List Bool × List Bool × List Bool × List Bool → List Bool × List Bool),
    ComputableInPolyTime (fun y : ℕ × List Bool × List Bool × List Bool =>
        payWords y.1 (pay y.1 y.2.1 y.2.2.1 y.2.2.2))
      (encProd encUnary (encProd encBits (encProd encBits encBits)))
      (encProd encBits (encProd encBits encBits)) ∧
    ComputableInPolyTime fin
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encProd encBits encBits) ∧
    ∀ k t (st : HonestState Sid k),
      fin (k, t, word (liveCode k) (toLive st),
          word ((Wire.response k).prod (bitsCode (label k))) st.replyVal,
          word (flight6 (batch k) (Wire.fields k)) (st.payVal
            (pay k t (word (liveCode k) (toLive st))
              (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal)).1
            (pay k t (word (liveCode k) (toLive st))
              (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal)).2.1
            (pay k t (word (liveCode k) (toLive st))
              (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal)).2.2)) =
        (word (Wire.realReply k) (ansOf fake st (schedQuery k t)).1,
          word (liveCode k) (liveAfter fake st (schedQuery k t)))

/-! ### Words of a decoded state -/

/-- The live word splits into the sender word, the first word and the rest. -/
theorem live_word {k : ℕ} (st : HonestState Sid k) :
    word (liveCode k) (toLive st) = word (State.sender k) st.sender ++
      (word (Wire.first k) st.first ++ word ((State.receiver k).prod ((clockCode k).prod
        (lazyCode k))) (st.receiver, st.clock, st.lazy)) := by
  rw [liveCode, word_prod, word_prod]
  rfl

/-- The state word after a classical step of a decoded state. -/
theorem stateEnc_classical (fake : Bool) (k : ℕ) (s : List Bool) (i : _) :
    stateEnc Sid k ((stateDecode Sid k s).classical fake i).2 =
      wordsEnc (staticNorm Sid k (staticPart s), cacheNorm Sid k (cachePart s),
        word (liveCode k) (toLive ((stateDecode Sid k s).classical fake i).2)) := by
  rw [← cacheDecode_norm]
  rfl

section Input
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {enc : X ↪ List Bool} {p : X → PPTParam 0} {r s : X → List Bool}
  (hk : ComputableInPolyTime (fun x => (p x).secParam) enc encUnary)
  (hr : ComputableInPolyTime r enc encBits) (hs : ComputableInPolyTime s enc encBits)
  (W : TableWords Sid)
include hk hs

omit [DecidableEq Sid] in
/-- The sender word of the decoded state. -/
theorem sender_ppt : ComputableInPolyTime (fun x => word (State.sender (p x).secParam)
    (stateDecode Sid (p x).secParam (s x)).sender) enc encBits := by
  refine (bitsTakeWithInput (live_ppt (Sid := Sid) hk hs) (State.width_sender.comp' hk)).of_enc_eq fun x => ?_
  rw [encBits_apply, encBits_apply, live_word, List.take_left' (length_word _ _)]

omit [DecidableEq Sid] in
/-- The first word of the decoded state. -/
theorem first_ppt : ComputableInPolyTime (fun x => word (Wire.first (p x).secParam)
    (stateDecode Sid (p x).secParam (s x)).first) enc encBits := by
  refine (bitsTakeWithInput (bitsDropWithInput (live_ppt (Sid := Sid) hk hs) (State.width_sender.comp' hk))
    (Wire.width_first.comp' hk)).of_enc_eq fun x => ?_
  rw [encBits_apply, encBits_apply, live_word, List.drop_left' (length_word _ _),
    List.take_left' (length_word _ _)]

include W hr

/-- **The party branch is polynomial time.** -/
theorem party_ppt (S : StepWords Sid fake) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w fake external (p x) (.inl (.inl ()), r x) (s x)) := by
  obtain ⟨f, hf, hspec⟩ := S.party
  have hW := hf.comp' (g := fun x => ((p x).secParam, r x,
      word (liveCode (p x).secParam) (toLive (stateDecode Sid (p x).secParam (s x)))))
    (hk.prod (hr.prod (live_ppt hk hs)))
  have hkeep := keep_ppt hk hs W
  have hout : ComputableInPolyTime (fun x =>
      ((f ((p x).secParam, r x, word (liveCode (p x).secParam)
          (toLive (stateDecode Sid (p x).secParam (s x))))).1,
        wordsEnc (staticNorm Sid (p x).secParam (staticPart (s x)),
          cacheNorm Sid (p x).secParam (cachePart (s x)),
          (f ((p x).secParam, r x, word (liveCode (p x).secParam)
            (toLive (stateDecode Sid (p x).secParam (s x))))).2)))
      enc (encProd encBits encBits) :=
    hW.fst'.prod ((hkeep.fst'.prod (hkeep.snd'.prod hW.snd')).of_enc_eq fun _ => rfl)
  refine hout.isOraclePPTOn.of_eq fun x => ?_
  rw [step_party, stateEnc_classical, hspec]

end Input

/-! ### The network step on words -/

section Net
variable (pay : (k : ℕ) → List Bool → List Bool → List Bool →
    (batch k).Pairs × (batch k).L × Correction (batch k))
  (fin : ℕ × List Bool × List Bool × List Bool × List Bool → List Bool × List Bool)

variable (Sid) in
/-- The live word of the decoded state. -/
abbrev liveW (k : ℕ) (s : List Bool) : List Bool := word (liveCode k) (toLive (stateDecode Sid k s))

variable (Sid) in
/-- The payload index chosen by `pay` at a reply word. -/
def payIdx (k : ℕ) (t s rw : List Bool) : PayIndex Sid :=
  (stateDecode Sid k s).payIndex (pay k t (liveW Sid k s) rw).1
    (pay k t (liveW Sid k s) rw).2.1 (pay k t (liveW Sid k s) rw).2.2

variable (Sid) in
/-- The output of the network step on words. -/
def netOutW (k : ℕ) (t s rw pw : List Bool) : List Bool × List Bool :=
  (true :: (fin (k, t, liveW Sid k s, rw, pw)).1,
    wordsEnc (staticNorm Sid k (staticPart s), cacheNorm Sid k (cachePart s),
      (fin (k, t, liveW Sid k s, rw, pw)).2))

variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {enc : X ↪ List Bool} {p : X → PPTParam 0} {r s : X → List Bool}
  (hk : ComputableInPolyTime (fun x => (p x).secParam) enc encUnary)
  (hr : ComputableInPolyTime r enc encBits) (hs : ComputableInPolyTime s enc encBits)
  (W : TableWords Sid)
include hk hr hs W

/-- **The routed network subcase is polynomial time.** -/
theorem net_ppt (S : StepWords Sid fake) (P : LazyPrograms Sid (DeviceOperation ⊕ Empty)) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w fake external (p x) (.inl (.inr ()), true :: r x) (s x)) := by
  obtain ⟨pay, fin, hpay, hfin, hspec⟩ := S.net
  have hl := live_ppt (Sid := Sid) hk hs
  have hv := readView_ppt hk hs W
  have hri : ComputableInPolyTime (fun x => (stateDecode Sid (p x).secParam (s x)).replyIndex) enc
      (ReplyIndex.enc Sid) :=
    (hv.prod ((sender_ppt (Sid := Sid) hk hs).prod (first_ppt (Sid := Sid) hk hs))).of_enc_eq fun _ => rfl
  have h1 := P.reply.ppt.preprocess hri
  have hpw := hpay.comp' (g := fun y : X × List Bool => ((p y.1).secParam, r y.1,
      liveW Sid (p y.1).secParam (s y.1), y.2))
    ((hk.comp' (fst _ _)).prod ((hr.comp' (fst _ _)).prod ((hl.comp' (fst _ _)).prod (snd _ _))))
  have hpi : ComputableInPolyTime (fun y : X × List Bool =>
      payIdx Sid pay (p y.1).secParam (r y.1) (s y.1) y.2) (encProd enc encBits) (PayIndex.enc Sid) :=
    ((hv.comp' (fst _ _)).prod (((sender_ppt (Sid := Sid) hk hs).comp' (fst _ _)).prod hpw)).of_enc_eq
      fun _ => rfl
  have h2 := P.payload.ppt.preprocess hpi
  have hkeep := (keep_ppt hk hs W).comp'
    (g := fun z : (X × List Bool) × List Bool => z.1.1) ((fst enc encBits).comp' (fst (encProd enc encBits) encBits))
  have hF := hfin.comp' (g := fun z : (X × List Bool) × List Bool => ((p z.1.1).secParam, r z.1.1,
      liveW Sid (p z.1.1).secParam (s z.1.1), z.1.2, z.2))
    ((hk.comp' ((fst _ _).comp' (fst _ _))).prod ((hr.comp' ((fst _ _).comp' (fst _ _))).prod
      ((hl.comp' ((fst _ _).comp' (fst _ _))).prod (((snd _ _).comp' (fst _ _)).prod (snd _ _)))))
  have hout : ComputableInPolyTime (fun z : (X × List Bool) × List Bool =>
      netOutW Sid fin (p z.1.1).secParam (r z.1.1) (s z.1.1) z.1.2 z.2)
      (encProd (encProd enc encBits) encBits) (encProd encBits encBits) :=
    ((bitsCons (const true) hF.fst').prod
      ((hkeep.fst'.prod (hkeep.snd'.prod hF.snd')).of_enc_eq (encD := encBits) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  have h3 := h2.bind_with (second := fun y pw =>
    (pure (netOutW Sid fin (p y.1).secParam (r y.1) (s y.1) y.2 pw) :
      FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool × List Bool))) hout.isOraclePPTOn
  have hprog := h1.bind_with (second := fun x rw => do
    let pw ← P.payload.run (payIdx Sid pay (p x).secParam (r x) (s x) rw)
    (pure (netOutW Sid fin (p x).secParam (r x) (s x) rw pw) :
      FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool × List Bool))) h3
  refine hprog.congr fun x State oracle t0 => ?_
  rw [step_routed_net]
  simp only [ProbOracleComp.runWith_bind, reply_word, PMF.pure_bind, payIdx, payload_word,
    netOutW, liveW, hspec]
  rw [← cacheDecode_norm]
  rfl

end Net

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
