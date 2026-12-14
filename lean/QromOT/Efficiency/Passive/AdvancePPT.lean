import QromOT.Efficiency.Passive.AdvanceWordsPPT

/-! Strict time for all phases of the active passive simulator. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open SimQPT (active imported importedLend)
open SimQPTExplicit (networkWord_ppt routedReady_ppt)
open HonestQPTFrame
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid] (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

variable {X : Type} {enc : X ↪ Word} {k cap : X → ℕ} {s : X → Word}

private theorem none_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => CertifiedFixedCodec.PassiveSchedule.noMessage (D (k x))) enc encBits :=
  (bitsReplicate false).comp ((realReply_width w).comp hk)

private theorem pollSender_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => pollSender (D (k x)) (s x)) enc encBits := by
  let ph j := isPhase_lift w j hk hs
  exact ComputableInPolyTime.ite ((ph 2).bool_or' (ph 3)) (response_lift w hk hs)
    (ComputableInPolyTime.ite ((ph 4).bool_or' (ph 5)) (payload_lift w hk hs (pairsAt_lift w hk hs)) (none_lift w hk))

private theorem pollReceiver_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => pollReceiver (D (k x)) (s x)) enc encBits := by
  let ph j := isPhase_lift w j hk hs
  exact ComputableInPolyTime.ite ((ph 1).bool_or' (ph 2)) (keys_lift w hk hs)
    (ComputableInPolyTime.ite (((ph 3).bool_or' (ph 4)).bool_or' (ph 5))
      (correction_lift w hk hs (choiceAt_lift w hk hs)) (none_lift w hk))

set_option maxHeartbeats 1900000 in
theorem wordAdvance_ppt (w : FieldWidths F D T) {read deliver sender : X → Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime cap enc encUnary)
    (hread : ComputableInPolyTime read enc encBool) (hdeliver : ComputableInPolyTime deliver enc encBool)
    (hsend : ComputableInPolyTime sender enc encBool) (hs : ComputableInPolyTime s enc encBits)
    (hu : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    (hY : IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      wordAdvance D sid external (k x) (cap x) (read x) (deliver x) (sender x) (s x)) := by
  let Op := DeviceOperation ⊕ (imported D sid external).Channel
  let empty := none_lift w hk
  let idle := (empty.prod hs).isOraclePPTOn (Operation := Op)
  let hpoll := ((ComputableInPolyTime.ite hsend (pollSender_lift w hk hs) (pollReceiver_lift w hk hs)).prod hs).isOraclePPTOn
    (Operation := Op)
  let ph j := isPhase_lift w j hk hs
  have hkeys := ((keys_lift w hk hs).prod (update_lift w 1 hk hs (ComputableInPolyTime.const []))).isOraclePPTOn
    (Operation := Op)
  have hresponse := ((response_lift w hk hs).prod (update_lift w 2 hk hs (ComputableInPolyTime.const []))).isOraclePPTOn
    (Operation := Op)
  let p := ComputableInPolyTime.fst enc encBits
  let r := ComputableInPolyTime.snd enc encBits
  have hcor := ((hu.preprocess hk).isOraclePPTOn (Operation := Op)).map_with
    (f := fun x u => correctionResult (D (k x)) (s x) u)
    ((correction_lift w (hk.comp p) (hs.comp p) r).prod (update_lift w 3 (hk.comp p) (hs.comp p) r))
  have hpay := ((hY.preprocess hk).isOraclePPTOn (Operation := Op)).map_with
    (f := fun x Y => payloadResult (D (k x)) (s x) Y)
    ((payload_lift w (hk.comp p) (hs.comp p) r).prod
      (update_lift w 4 (hk.comp p) (hs.comp p) (bitsAppend (choiceAt_lift w (hk.comp p) (hs.comp p)) r)))
  let ready dir := networkWord_ppt D sid external encBool (fun _ => [true,false,false,false]) cap _
    (ComputableInPolyTime.const _) hc (routedReady_ppt dir)
  let p₂ := ComputableInPolyTime.fst enc encBool
  let b₂ := ComputableInPolyTime.snd enc encBool
  have hguard {p : X → FunctionOracleComp Op (Word × Word)}
      (hp : IsOraclePPTOn enc (encProd encBits encBits) p) :
      IsOraclePPTOn (encProd enc encBool) (encProd encBits encBits)
        (fun a : X × Bool => if a.2 then p a.1 else pure (CertifiedFixedCodec.PassiveSchedule.noMessage (D (k a.1)),s a.1)) :=
    IsOraclePPTOn.ite b₂ (hp.preprocess p₂) (idle.preprocess p₂)
  have hactive (dir : Bool) {p : X → FunctionOracleComp Op (Word × Word)}
      (hp : IsOraclePPTOn enc (encProd encBits encBits) p) :
      IsOraclePPTOn enc (encProd encBits encBits) (fun x => do
        let b ← SimQPTExplicit.networkWord D sid external [true,false,false,false] (cap x)
          (SimQPTExplicit.routedReady dir)
        if b then p x else pure (CertifiedFixedCodec.PassiveSchedule.noMessage (D (k x)),s x)) := by
    apply IsOraclePPTOn.bind_with (ready dir)
    exact hguard hp
  have hcorr := hactive false hcor
  have hpayload := hactive true hpay
  have hfin := networkWord_ppt D sid external encUnit (fun _ => [true,false,true,false]) cap _
    (ComputableInPolyTime.const _) hc (ComputableInPolyTime.const ())
  have hdone := hfin.map_with (f := fun x _ => finishResult (D (k x)) (s x)) (by
    let p' := ComputableInPolyTime.fst enc encUnit
    exact (empty.comp p').prod (update_lift w 5 (hk.comp p') (hs.comp p')
      (bitsAppend (choiceAt_lift w (hk.comp p') (hs.comp p')) (pairsAt_lift w (hk.comp p') (hs.comp p')))))
  have hword := IsOraclePPTOn.ite (condition := fun x => read x) hread hpoll
    (IsOraclePPTOn.ite (condition := fun x => deliver x) hdeliver
    (IsOraclePPTOn.ite (condition := fun x => sender x) hsend
      (IsOraclePPTOn.ite (condition := fun x => isPhase (D (k x)) (s x) 1) (ph 1) hresponse (IsOraclePPTOn.ite (condition := fun x => isPhase (D (k x)) (s x) 3) (ph 3) hpayload idle))
      (IsOraclePPTOn.ite (condition := fun x => isPhase (D (k x)) (s x) 0) (ph 0) hkeys (IsOraclePPTOn.ite (condition := fun x => isPhase (D (k x)) (s x) 2) (ph 2) hcorr (IsOraclePPTOn.ite (condition := fun x => isPhase (D (k x)) (s x) 4) (ph 4) hdone idle)))) idle)
  refine hword.of_eq fun x => ?_
  dsimp only [wordAdvance,Function.comp_apply]
  rfl

end QromOT.BatchOT.Global.PassiveQPTAdvance
