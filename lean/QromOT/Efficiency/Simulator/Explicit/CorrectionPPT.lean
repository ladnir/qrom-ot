import QromOT.Efficiency.Simulator.Explicit.CorrectionProgram

/-! # Strict bound for the complete native correction activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTField HonestQPTReadWord HonestQPTFirst HonestQPTState
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k cap : X → ℕ}
  {seed corr labels salt other core f5 box : X → List Bool}

theorem correctionProgram_ppt
    (w : FieldWidths F D T) (ws : WidthFields F T D H tail) (wa : LocalWidths F)
    (mv : MessageValidation F D) (hk : ComputableInPolyTime k i encUnary)
    (hcap : ComputableInPolyTime cap i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hc : ComputableInPolyTime corr i encBits)
    (hl : ComputableInPolyTime labels i encBits) (he : ComputableInPolyTime salt i encBits)
    (ho : ComputableInPolyTime other i encBits) (hcore : ComputableInPolyTime core i encBits)
    (hf : ComputableInPolyTime f5 i encBits) (hb : ComputableInPolyTime box i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => correctionProgram D sid external R A B (k x) (cap x) (seed x) (corr x) (labels x) (salt x)
        (other x) (core x) (f5 x) (box x)) := by
  let Op := DeviceOperation ⊕ (imported D sid external).Channel
  let E := encProd i encBits
  let U := encFinite Unit
  let p := fst i encBits
  let v := snd i encBits
  let quiet (x : X) := correctionFinish (T (k x)) (D (k x)) (core x) (f5 x) (box x) [] false
  have hQuiet : ComputableInPolyTime quiet i encBits :=
    correctionFinish_ppt ws hk hcore hf hb (const []) (const false)
  let chosenAt (x : X) := networkWord D sid external (selectRequest (D (k x))
    (selectedChoice A B (k x) (seed x) (labels x) (corr x))) (cap x) (fun _ => ())
  let deliveredAt (x : X) := networkWord D sid external [true,false,true,false] (cap x) (fun _ => ())
  let polledAt (x : X) := networkWord D sid external (pollRequest (D (k x))) (cap x) (canonicalReceiverOutput D (k x))
  have hChosen : IsOraclePPTOn i U chosenAt :=
    networkWord_ppt D sid external U _ _ _ (selectRequest_ppt w.n w.message hk
      (selectedChoice_ppt A B w hk hs hl hc)) hcap (const ())
  have hDelivered : IsOraclePPTOn i U deliveredAt :=
    networkWord_ppt D sid external U _ _ _ (const [true,false,true,false]) hcap (const ())
  have hPoll : IsOraclePPTOn i encBits polledAt := by
    have raw := networkWord_ppt D sid external encBits _ _ _
      (pollRequest_ppt w.n w.message hk) hcap (id' (encIn := encBits))
    have hpost := (canonicalReceiverOutput_ppt D w.n w.message mv).comp ((hk.comp p).prod v)
    exact (raw.map_with (f := fun x w => canonicalReceiverOutput D (k x) w) hpost).of_eq
      fun x => by simp only [polledAt,networkWord,Functor.map_map]
  let pads (p : X × List Bool) := correctionPayloadWord D sid external R A B (k p.1) (seed p.1)
    (corr p.1) (labels p.1) (salt p.1) (p.2.drop 2) (other p.1)
  have hpads : IsOraclePPTOn E encBits pads :=
    correctionPayloadWord_ppt D sid external R A B w wa (hk.comp p) (hs.comp p) (hc.comp p)
      (hl.comp p) (he.comp p) (bitsDropWithInput v (const 2)) (ho.comp p)
  let finish (p : X × List Bool) (payload : List Bool) :=
    correctionFinish (T (k p.1)) (D (k p.1)) (core p.1) (f5 p.1) (box p.1) payload true
  let root := p.comp (fst E encBits)
  have hfinish : ComputableInPolyTime (fun p : (X × List Bool) × List Bool => finish p.1 p.2)
      (encProd E encBits) encBits :=
    correctionFinish_ppt ws (hk.comp root) (hcore.comp root) (hf.comp root) (hb.comp root) (snd E encBits) (const true)
  let afterPoll (x : X) (w : List Bool) :=
    if outputReady w then finish (x,w) <$> pads (x,w) else pure (quiet x)
  have hAfterPoll : IsOraclePPTOn E encBits (fun x => afterPoll x.1 x.2) :=
    IsOraclePPTOn.ite (outputReady_ppt.comp v) (hpads.map_with (f := finish) hfinish)
      (hQuiet.comp p).isOraclePPTOn
  have hPollRun : IsOraclePPTOn i encBits (fun x => polledAt x >>= afterPoll x) :=
    hPoll.bind_with (second := afterPoll) hAfterPoll
  let afterDelivery (x : X) (_ : Unit) := polledAt x >>= afterPoll x
  let afterChoose (x : X) (_ : Unit) := deliveredAt x >>= afterDelivery x
  have hAfterDelivery : IsOraclePPTOn (encProd i U) encBits (fun x => afterDelivery x.1 x.2) :=
    hPollRun.preprocess (fst i U)
  have hAfterChoose : IsOraclePPTOn (encProd i U) encBits (fun x => afterChoose x.1 x.2) :=
    (hDelivered.bind_with (second := afterDelivery) hAfterDelivery).preprocess (fst i U)
  let handleActive (x : X) := chosenAt x >>= afterChoose x
  have hActive : IsOraclePPTOn i encBits handleActive := hChosen.bind_with (second := afterChoose) hAfterChoose
  let readiness (x : X) := networkWord D sid external [true,false,false,false] (cap x) (routedReady true)
  have hReady : IsOraclePPTOn i encBool readiness :=
    networkWord_ppt D sid external encBool _ _ _ (const [true,false,false,false]) hcap (routedReady_ppt true)
  let afterStatus (x : X) (b : Bool) := if b then handleActive x else pure (quiet x)
  have hAfterStatus : IsOraclePPTOn (encProd i encBool) encBits (fun x => afterStatus x.1 x.2) :=
    IsOraclePPTOn.ite (snd i encBool) (hActive.preprocess (fst i encBool)) ((hQuiet.comp (fst i encBool)).isOraclePPTOn)
  exact (hReady.bind_with (second := afterStatus) hAfterStatus).of_eq fun x => by
    simp only [correctionProgram,readiness,afterStatus,handleActive,afterChoose,afterDelivery,
      afterPoll,chosenAt,deliveredAt,polledAt,pads,finish,quiet,map_eq_pure_bind]

end QromOT.BatchOT.Global.SimQPTExplicit
