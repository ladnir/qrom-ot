import QromOT.Grouped.Certified.HonestSlot.WordsAux.Corr
import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Network

/-! # X5w (network): the network step of the honest-slot machine on words

A network activation at schedule `q` shows `answerWith ... (Lazy.ask q x) c` and ticks the clock
(`HonestState.classical_network`). On the normalized schedule word, the live word, the reply word
and the payload word:

* `ansR`, `ansZ`: the reply word and the new lazy cache word, by the kind of the shown entry
  (`ask_words`); the payload word is used only for `.last σ M` on an empty payload cache;
* **`netW`** (`net_exact`, `netW_ppt`): the reply word and the new live word;
* `payOf` (`payWordsW_exact`): the payload index `(M, δ, u)` read at `.last σ M`, from the decoded
  live data and reply;
* **`honest_net_words`**: the `net` field of `StepWords`.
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
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open HonestQPTFrame (slice slice_lift)
open FS.Growing
open Wire (fields)
open PublicRun (Clock)
open HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The clock slots of a live word -/

/-- The clock tag word of a live word. -/
def lwTag (k : ℕ) (lw : List Bool) : List Bool := clkTagW (liveClock k lw)

/-- The pairs option word of a live word. -/
def lwM (k : ℕ) (lw : List Bool) : List Bool := clkMW k (liveClock k lw)

/-- The choice option word of a live word. -/
def lwB (k : ℕ) (lw : List Bool) : List Bool := clkBW k (liveClock k lw)

theorem lwTag_word {k : ℕ} (l : Live k) : lwTag k (word (liveCode k) l) = tagWord (ctag l.2.2.2.1) := by
  rw [lwTag, liveClock_word, clkTagW_word]

theorem lwM_word {k : ℕ} (l : Live k) :
    lwM k (word (liveCode k) l) = word (State.memPairs k) (cM l.2.2.2.1) := by
  rw [lwM, liveClock_word, clkMW_word]

theorem lwB_word {k : ℕ} (l : Live k) :
    lwB k (word (liveCode k) l) = word (State.memChoice k) (cB l.2.2.2.1) := by
  rw [lwB, liveClock_word, clkBW_word]

/-! ### The network step on words -/

/-- The shown payload word: cached, else the read payload word `pw`. -/
def lastR (k : ℕ) (zw pw : List Bool) : List Bool :=
  if (payOpt k zw).headD false then (payOpt k zw).drop 1 else pw

/-- The cache word after showing a payload. -/
def lastZ (k : ℕ) (zw rw pw : List Bool) : List Bool :=
  if (payOpt k zw).headD false then zw else (true :: Rword k zw rw) ++ (true :: pw)

/-- The reply word of a network activation. -/
def ansR (fake : Bool) (k : ℕ) (ts lw rw pw : List Bool) : List Bool :=
  if wK ts (lwTag k lw) then NetworkAux.mailWord k 0 (firstW k lw)
  else if wR ts (lwTag k lw) then
    NetworkAux.mailWord k 1 ((Rword k (liveLazy k lw) rw).take (Wire.response k).width)
  else if wT ts (lwTag k lw) (lwB k lw) then
    NetworkAux.mailWord k 2 (corrWW k lw (Rword k (liveLazy k lw) rw) (sigW fake k (lwB k lw)))
  else if wL ts (lwTag k lw) (lwM k lw) then
    NetworkAux.mailWord k 3 (lastR k (liveLazy k lw) pw)
  else List.replicate (Wire.realReply k).width false

/-- The lazy cache word after a network activation. -/
def ansZ (k : ℕ) (ts lw rw pw : List Bool) : List Bool :=
  if wK ts (lwTag k lw) then liveLazy k lw
  else if wR ts (lwTag k lw) then (true :: Rword k (liveLazy k lw) rw) ++ payOpt k (liveLazy k lw)
  else if wT ts (lwTag k lw) (lwB k lw) then
    (true :: Rword k (liveLazy k lw) rw) ++ payOpt k (liveLazy k lw)
  else if wL ts (lwTag k lw) (lwM k lw) then
    lastZ k (liveLazy k lw) rw pw
  else liveLazy k lw

/-- **The network step on words**: the reply word and the new live word. -/
def netW (fake : Bool) (k : ℕ) (ts lw rw pw : List Bool) : List Bool × List Bool :=
  (ansR fake k ts lw rw pw,
    liveSet k lw (clkMake (tickW ts (lwTag k lw) (lwM k lw) (lwB k lw)) (lwM k lw) (lwB k lw))
      (ansZ k ts lw rw pw))

/-- **The payload index** shown at `.last σ M`: the shown pairs, the offset of the reply and the
correction. -/
def payOf (fake : Bool) (k : ℕ) (l : Live k) (r : (shape k).Response × (batch k).L) :
    (batch k).Pairs × (batch k).L × Correction (batch k) :=
  ((Lazy.pick fake ((cB l.2.2.2.1).getD 0) ((cM l.2.2.2.1).getD 0)).2, (l.2.2.2.2.1.getD r).2,
    Lazy.corr l.1 l.2.2.1.choice l.2.2.1.matrix (l.2.2.2.2.1.getD r).2
      (Lazy.pick fake ((cB l.2.2.2.1).getD 0) ((cM l.2.2.2.1).getD 0)).1)

theorem lazy_some {k : ℕ} (R : (shape k).Response × (batch k).L) (po : Option (Payload (batch k))) :
    word (lazyCode k) (some R, po) = (true :: word (replyCode k) R) ++ word (option (payCode k)) po := by
  rw [lazyCode, CertifiedFixedCodec.word_prod, NetworkAux.opt_some]

theorem lazy_some_some {k : ℕ} (R : (shape k).Response × (batch k).L) (Y : Payload (batch k)) :
    word (lazyCode k) (some R, some Y) =
      (true :: word (replyCode k) R) ++ (true :: word (payCode k) Y) := by
  rw [lazy_some, NetworkAux.opt_some]

/-- The answer and cache words of a network activation. -/
theorem ans_exact (fake : Bool) {k : ℕ} (q : (shape k).Schedule) (l : Live k)
    (r : (shape k).Response × (batch k).L)
    (pv : (batch k).Pairs → (batch k).L → Correction (batch k) → Payload (batch k)) :
    (ansR fake k (word (Wire.schedule k) q) (word (liveCode k) l) (word (replyCode k) r)
        (word (payCode k) (pv (payOf fake k l r).1 (payOf fake k l r).2.1 (payOf fake k l r).2.2)),
      ansZ k (word (Wire.schedule k) q) (word (liveCode k) l) (word (replyCode k) r)
        (word (payCode k) (pv (payOf fake k l r).1 (payOf fake k l r).2.1 (payOf fake k l r).2.2))) =
      (word (Wire.realReply k) (answerWith l.1 l.2.1 l.2.2.1.choice l.2.2.1.matrix fake r pv
          (Lazy.ask q l.2.2.2.1) l.2.2.2.2).1,
        word (lazyCode k) (answerWith l.1 l.2.1 l.2.2.1.choice l.2.2.1.matrix fake r pv
          (Lazy.ask q l.2.2.2.1) l.2.2.2.2).2) := by
  obtain ⟨s, f, rc, x, co, po⟩ := l
  dsimp only
  have hz : liveLazy k (word (liveCode k) (s, f, rc, x, co, po)) = word (lazyCode k) (co, po) :=
    liveLazy_word _
  have hR : Rword k (word (lazyCode k) (co, po)) (word (replyCode k) r) =
      word (replyCode k) (co.getD r) := Rword_word _ r
  have hp : payOpt k (word (lazyCode k) (co, po)) = word (option (payCode k)) po := payOpt_word _
  have hT : lwTag k (word (liveCode k) (s, f, rc, x, co, po)) = tagWord (ctag x) := lwTag_word _
  have hM : lwM k (word (liveCode k) (s, f, rc, x, co, po)) = word (State.memPairs k) (cM x) :=
    lwM_word _
  have hB : lwB k (word (liveCode k) (s, f, rc, x, co, po)) = word (State.memChoice k) (cB x) :=
    lwB_word _
  have hF : firstW k (word (liveCode k) (s, f, rc, x, co, po)) = word (Wire.first k) f :=
    firstW_word _
  have hσ : sigW fake k (word (State.memChoice k) (cB x)) =
      word (choice (batch k)) (Lazy.pick fake ((cB x).getD 0) 0).1 := sigW_word fake _ 0
  have hcw : corrWW k (word (liveCode k) (s, f, rc, x, co, po)) (word (replyCode k) (co.getD r))
      (word (choice (batch k)) (Lazy.pick fake ((cB x).getD 0) 0).1) =
      word (flight5 (batch k) (fields k))
        (Lazy.corr s rc.choice rc.matrix (co.getD r).2 (Lazy.pick fake ((cB x).getD 0) 0).1) :=
    corrWW_exact _ _ _
  simp only [ansR, ansZ, hT, hM, hB, hF, hz, hR, hp, hσ, hcw]
  rw [ask_words q x]
  split_ifs
  · simp only [answerWith]; rw [NetworkAux.mail_keys]
  · simp only [answerWith]
    rw [replyTake, NetworkAux.mail_response, lazy_some]
  · simp only [answerWith]
    rw [NetworkAux.mail_correction, lazy_some]
  · cases po with
    | some y =>
      simp only [answerWith, lastR, lastZ, hp, NetworkAux.opt_some, List.headD_cons, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero]
      rw [NetworkAux.mail_payload]
    | none =>
      simp only [answerWith, lastR, lastZ, hp, hR, NetworkAux.opt_head, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      rw [NetworkAux.mail_payload, lazy_some_some]
      rfl
  · simp only [answerWith]; rw [NetworkAux.mail_none]

/-- **Exactness of the network step on words.** -/
theorem net_exact (fake : Bool) {k : ℕ} (q : (shape k).Schedule) (l : Live k)
    (r : (shape k).Response × (batch k).L)
    (pv : (batch k).Pairs → (batch k).L → Correction (batch k) → Payload (batch k)) :
    netW fake k (word (Wire.schedule k) q) (word (liveCode k) l) (word (replyCode k) r)
        (word (payCode k) (pv (payOf fake k l r).1 (payOf fake k l r).2.1 (payOf fake k l r).2.2)) =
      (word (Wire.realReply k) (answerWith l.1 l.2.1 l.2.2.1.choice l.2.2.1.matrix fake r pv
          (Lazy.ask q l.2.2.2.1) l.2.2.2.2).1,
        word (liveCode k) (l.1, l.2.1, l.2.2.1, Lazy.tick q l.2.2.2.1,
          (answerWith l.1 l.2.1 l.2.2.1.choice l.2.2.1.matrix fake r pv
            (Lazy.ask q l.2.2.2.1) l.2.2.2.2).2)) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (ans_exact fake q l r pv)
  have hc := tick_words q l.2.2.2.1
  simp only [netW, lwTag_word, lwM_word, lwB_word]
  rw [← hc, h1, h2, liveSet_word]

/-! ### The payload index on words -/

/-- The payload index words from the live word and the reply word. -/
def payWordsW (fake : Bool) (k : ℕ) (lw rw : List Bool) : List Bool × List Bool × List Bool :=
  (mW fake k (lwM k lw), (Rword k (liveLazy k lw) rw).drop (Wire.response k).width,
    corrWW k lw (Rword k (liveLazy k lw) rw) (sigW fake k (lwB k lw)))

theorem payWordsW_exact (fake : Bool) {k : ℕ} (l : Live k) (r : (shape k).Response × (batch k).L) :
    payWordsW fake k (word (liveCode k) l) (word (replyCode k) r) = payWords k (payOf fake k l r) := by
  rw [payWordsW, lwM_word, lwB_word, liveLazy_word, Rword_word, replyDrop,
    sigW_word fake _ ((cM l.2.2.2.1).getD 0), corrWW_exact,
    mW_word fake ((cB l.2.2.2.1).getD 0)]
  rfl

/-- The default read reply (the decoding of the all-zero word). -/
def replyDefault : DefaultWord replyCode :=
  SimState.fullDefault (c := replyCode) uniform_replyCode.width
    fun k => Wire.full_prod (Wire.full_response k) (Wire.full_bits _)

/-- **The payload index** chosen from the words. -/
def pay (fake : Bool) (k : ℕ) (_t lw rw : List Bool) :
    (batch k).Pairs × (batch k).L × Correction (batch k) :=
  payOf fake k (readWord (liveCode k) (liveDefault.val k) lw)
    (readWord ((Wire.response k).prod (bitsCode (label k))) (replyDefault.val k) rw)

/-! ### Polynomial time -/

section Lift
variable {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} (hk : ComputableInPolyTime κ enc encUnary)
  {ts lw rw pw : X → List Bool} (hs : ComputableInPolyTime ts enc encBits)
  (hl : ComputableInPolyTime lw enc encBits) (hr : ComputableInPolyTime rw enc encBits)
  (hp : ComputableInPolyTime pw enc encBits)
include hk

theorem mailWord_lift' (j : Fin 4) {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => NetworkAux.mailWord (κ x) j (w x)) enc encBits := by
  have hpad : ComputableInPolyTime (fun x => NetworkAux.msgPad (κ x) j) enc encUnary :=
    unary_sub' ((maxWidth_ppt Wire.width_messageFields).comp hk) ((Wire.width_messageFields j).comp hk)
  refine (bitsAppend (const [true]) (bitsAppend (bitsAppend (const (tagWord j)) hw)
    ((bitsReplicate false).comp hpad))).of_enc_eq fun x => ?_
  simp [NetworkAux.mailWord]

include hs hl hr hp

theorem netW_ppt (fake : Bool) :
    ComputableInPolyTime (fun x => netW fake (κ x) (ts x) (lw x) (rw x) (pw x)) enc
      (encProd encBits encBits) := by
  have hc := liveClock_ppt hk hl
  have htw : ComputableInPolyTime (fun x => lwTag (κ x) (lw x)) enc encBits := clkTagW_ppt hc
  have hmo : ComputableInPolyTime (fun x => lwM (κ x) (lw x)) enc encBits := clkMW_ppt hk hc
  have hbo : ComputableInPolyTime (fun x => lwB (κ x) (lw x)) enc encBits := clkBW_ppt hk hc
  have hz := liveLazy_ppt hk hl
  have hR := Rword_ppt hk hz hr
  have hpo := payOpt_ppt hk hz
  have hph : ComputableInPolyTime (fun x => (payOpt (κ x) (liveLazy (κ x) (lw x))).headD false)
    enc encBool := (headD false).comp hpo
  have hRc := bitsCons (const true) hR
  have hans : ComputableInPolyTime (fun x => ansR fake (κ x) (ts x) (lw x) (rw x) (pw x)) enc
      encBits :=
    (wK_ppt hs htw).ite (mailWord_lift' hk 0 (firstW_ppt hk hl))
      ((wR_ppt hs htw).ite (mailWord_lift' hk 1 (bitsTakeWithInput hR (Wire.width_response.comp hk)))
        ((wT_ppt hs htw hbo).ite (mailWord_lift' hk 2 (corrWW_ppt hk hl hR (sigW_ppt hk fake hbo)))
          ((wL_ppt hs htw hmo).ite
            (mailWord_lift' hk 3 (hph.ite (bitsDropWithInput hpo (const 1)) hp))
            ((bitsReplicate false).comp (Wire.width_realReply.comp hk)))))
  have hlz : ComputableInPolyTime (fun x => ansZ (κ x) (ts x) (lw x) (rw x) (pw x)) enc encBits :=
    (wK_ppt hs htw).ite hz
      ((wR_ppt hs htw).ite (bitsAppend hRc hpo)
        ((wT_ppt hs htw hbo).ite (bitsAppend hRc hpo)
          ((wL_ppt hs htw hmo).ite (hph.ite hz (bitsAppend hRc (bitsCons (const true) hp))) hz)))
  exact hans.prod (liveSet_ppt hk hl (clkMake_ppt (tickW_ppt hs htw hmo hbo) hmo hbo) hlz)

omit hs hp

theorem payWordsW_ppt (fake : Bool) :
    ComputableInPolyTime (fun x => payWordsW fake (κ x) (lw x) (rw x)) enc
      (encProd encBits (encProd encBits encBits)) := by
  have hc := liveClock_ppt hk hl
  have hmo : ComputableInPolyTime (fun x => lwM (κ x) (lw x)) enc encBits := clkMW_ppt hk hc
  have hbo : ComputableInPolyTime (fun x => lwB (κ x) (lw x)) enc encBits := clkBW_ppt hk hc
  have hR := Rword_ppt hk (liveLazy_ppt hk hl) hr
  exact (mW_ppt hk fake hmo).prod ((bitsDropWithInput hR (Wire.width_response.comp hk)).prod
    (corrWW_ppt hk hl hR (sigW_ppt hk fake hbo)))

end Lift

/-! ### The `net` field -/

theorem liveNorm_lift {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} {w : X → List Bool}
    (hk : ComputableInPolyTime κ enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => word (liveCode (κ x)) (readWord (liveCode (κ x))
      (liveDefault.val (κ x)) (w x))) enc encBits := by
  have h := liveNorm_ppt.comp (hk.prod hw)
  simp only [Function.comp_def] at h
  exact h

theorem replyNorm_lift {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} {w : X → List Bool}
    (hk : ComputableInPolyTime κ enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => word (replyCode (κ x)) (readWord (replyCode (κ x))
      (replyDefault.val (κ x)) (w x))) enc encBits := by
  have hkw : ComputableInPolyTime (fun x => (κ x, w x)) enc encSizedWord := hk.prod hw
  have h := (normalize_ppt replyCode replyDefault.val uniform_replyCode.valid replyDefault.ppt).comp hkw
  simp only [Function.comp_def] at h
  exact h

theorem schedNorm_lift {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} {w : X → List Bool}
    (hk : ComputableInPolyTime κ enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => word (Wire.schedule (κ x)) (readWord (Wire.schedule (κ x))
      (.read 0) (w x))) enc encBits := by
  have hkw : ComputableInPolyTime (fun x => (κ x, w x)) enc encSizedWord := hk.prod hw
  have h := (normalize_ppt Wire.schedule (fun _ => .read 0) Wire.valid_schedule
    Wire.default_schedule_ppt).comp hkw
  simp only [Function.comp_def] at h
  exact h

variable (Sid) in
/-- **X5w: the `net` field of `StepWords`.** -/
theorem honest_net_words (fake : Bool) :
    ∃ (pay : (k : ℕ) → List Bool → List Bool → List Bool →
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
            word (liveCode k) (liveAfter fake st (schedQuery k t))) := by
  refine ⟨pay fake, fun y => netW fake y.1
      (word (Wire.schedule y.1) (readWord (Wire.schedule y.1) (.read 0) y.2.1)) y.2.2.1 y.2.2.2.1
      y.2.2.2.2, ?_, ?_, fun k t st => ?_⟩
  · have hk := fst encUnary (encProd encBits (encProd encBits encBits))
    have hl := liveNorm_lift hk (snd _ _).snd'.fst'
    have hr := replyNorm_lift hk (snd _ _).snd'.snd'
    refine (payWordsW_ppt hk hl hr fake).of_enc_eq fun y => ?_
    exact congrArg _ (payWordsW_exact fake _ _).symm
  · have hk := fst encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))
    have hy := snd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))
    exact netW_ppt hk (schedNorm_lift hk hy.fst') hy.snd'.fst' hy.snd'.snd'.fst' hy.snd'.snd'.snd'
      fake
  · have hpay : pay fake k t (word (liveCode k) (toLive st))
        (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal) =
        payOf fake k (toLive st) st.replyVal := by
      have h1 : readWord (liveCode k) (liveDefault.val k) (word (liveCode k) (toLive st)) =
          toLive st := readWord_word _ _ _
      have h2 : readWord ((Wire.response k).prod (bitsCode (label k))) (replyDefault.val k)
          (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal) = st.replyVal :=
        readWord_word _ _ _
      unfold pay
      rw [h1, h2]
    simp only [hpay]
    exact net_exact fake (schedQuery k t) (toLive st) st.replyVal st.payVal

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
