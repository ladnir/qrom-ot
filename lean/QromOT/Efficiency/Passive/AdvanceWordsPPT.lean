import QromOT.Efficiency.Passive.AdvanceExact

/-! Uniform word operations on the simulator's active view and phase. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame
open HonestQPTState (TapeFields)
open SimQPT (active passiveStage view digestCode checks both)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem tagWidth (w : FieldWidths F D T) : HasWidth (fun k => checks (F k) (D k) (both zmod2Code)) :=
  width_pi (ComputableInPolyTime.const 2) w.checks

theorem viewWidth (w : FieldWidths F D T) : HasWidth (fun k => view (F k) (D k)) :=
  width_prod (flight1_width w) (width_prod (packet_width w) (width_prod w.digest
    (width_prod w.seed (width_prod (tagWidth w) (width_prod w.outSeed w.outSalt)))))

theorem stageWidth (w : FieldWidths F D T) : HasWidth (fun k => passiveStage (F k) (D k)) := by
  unfold passiveStage
  apply width_tagged
  intro i
  fin_cases i
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact choices_width w
  · exact width_prod (choices_width w) (pairs_width w)
  · exact width_prod (choices_width w) (pairs_width w)

theorem activeWidth (w : FieldWidths F D T) : HasWidth (fun k => active (F k) (D k)) :=
  width_prod (viewWidth w) (stageWidth w)

theorem tagStart_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => tagStart (F k)) encUnary encUnary :=
  unary_add' (unary_add' (unary_add' (flight1_width w) (packet_width w)) w.digest) w.seed

theorem outSeedStart_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => outSeedStart (D k)) encUnary encUnary :=
  unary_add' (tagStart_width w) (tagWidth w)

theorem outSaltStart_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => outSaltStart (D k)) encUnary encUnary :=
  unary_add' (outSeedStart_width w) w.outSeed

variable {X : Type} {enc : X ↪ Word} {k : X → ℕ} {s u Y : X → Word}

theorem isPhase_lift (w : FieldWidths F D T) (j : Fin 6) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => isPhase (D (k x)) (s x) j) enc encBool :=
  decide_eq' (slice_lift hs ((viewWidth w).comp hk) (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const (tagWord j))

theorem choiceAt_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => choiceAt (D (k x)) (s x)) enc encBits :=
  slice_lift hs (unary_add' ((viewWidth w).comp hk) (ComputableInPolyTime.const 3)) ((choices_width w).comp hk)

theorem pairsAt_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => pairsAt (D (k x)) (s x)) enc encBits :=
  slice_lift hs (unary_add' (unary_add' ((viewWidth w).comp hk) (ComputableInPolyTime.const 3))
    ((choices_width w).comp hk)) ((pairs_width w).comp hk)

theorem update_lift (w : FieldWidths F D T) (j : Fin 6) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun x => update (D (k x)) (s x) j (u x)) enc encBits :=
  bitsAppend (bitsTakeWithInput hs ((viewWidth w).comp hk))
    (tag_ppt (ComputableInPolyTime.const (tagWord j)) hu ((stageWidth w).comp hk))

theorem keys_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => keys (D (k x)) (s x)) enc encBits :=
  encodeMessage_ppt w hk (ComputableInPolyTime.const [false,false])
    (bitsTakeWithInput hs ((flight1_width w).comp hk))

theorem response_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => response (D (k x)) (s x)) enc encBits :=
  encodeMessage_ppt w hk (ComputableInPolyTime.const [true,false])
    (bitsAppend (slice_lift hs ((flight1_width w).comp hk) ((packet_width w).comp hk))
      (slice_lift hs ((tagStart_width w).comp hk) ((tagWidth w).comp hk)))

theorem correction_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun x => correction (D (k x)) (s x) (u x)) enc encBits :=
  encodeMessage_ppt w hk (ComputableInPolyTime.const [false,true])
    (bitsAppend (slice_lift hs ((outSeedStart_width w).comp hk) (w.outSeed.comp hk)) hu)

theorem payload_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) (hy : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => payload (D (k x)) (s x) (Y x)) enc encBits :=
  encodeMessage_ppt w hk (ComputableInPolyTime.const [true,true])
    (bitsAppend (slice_lift hs ((outSaltStart_width w).comp hk) (w.outSalt.comp hk)) hy)

end QromOT.BatchOT.Global.PassiveQPTAdvance
