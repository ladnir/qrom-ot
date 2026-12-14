import QromOT.Efficiency.Simulator.Explicit.KeysProgram

/-! # Strict word certificate of the actual receiver keys activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTField HonestQPTReadWord HonestQPTFirst HonestQPTState HonestQPTTags
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

private theorem bindingWriteWord_ppt_as_raw {Sid X : Type} [Session Sid] {F : ℕ → Params}
    {i : X ↪ List Bool} {k : X → ℕ} (sid : Sid) {p h : X → List Bool}
    (ha : ComputableInPolyTime (fun x => GlobalLayout.addressBits (F (k x)) Sid) i encUnary)
    (hb : ComputableInPolyTime (fun x => GlobalLayout.answerBits (F (k x))) i encUnary)
    (hp : ComputableInPolyTime p i encBits) (hh : ComputableInPolyTime h i encBits) :
    ComputableInPolyTime (fun x => bindingWriteWord (F (k x)) sid (p x) (h x)) i encBits :=
  delimit.comp (bitsAppend (bitsAppend (HonestQPTAddrWord.place_lift sid .bind ha hp) hh)
    ((bitsReplicate false).comp (unary_sub' hb (length_bits.comp hh))))
variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k cap : X → ℕ}
  {keys labels salt d0 d1 coins digest core stable box : X → List Bool}

theorem receiverCommit_ppt
    (ws : WidthFields F T D H tail) {seed response : X → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hcap : ComputableInPolyTime cap i encUnary)
    (addr : ComputableInPolyTime (fun j => GlobalLayout.addressBits (F j) Sid) encUnary encUnary)
    (ans : ComputableInPolyTime (fun j => GlobalLayout.answerBits (F j)) encUnary encUnary)
    (hh : ComputableInPolyTime digest i encBits) (hcore : ComputableInPolyTime core i encBits)
    (hst : ComputableInPolyTime stable i encBits) (hbox : ComputableInPolyTime box i encBits)
    (hs : ComputableInPolyTime seed i encBits) (hf : ComputableInPolyTime response i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => do
        let ok ← networkWord D sid external (true :: true ::
          bindingWriteWord (F (k x)) sid ((response x).take (packetCode (F (k x))).width) (digest x))
          (cap x) routedInstall
        pure (receiverKeysFinishWord (D (k x)) (core x) (stable x) (box x) (seed x) (response x) ok)) := by
  let pkt := bitsTakeWithInput hf ((width_pkt ws).comp hk)
  have req := bindingWriteWord_ppt_as_raw sid (addr.comp hk) (ans.comp hk) pkt hh
  let install (x : X) := networkWord D sid external (true :: true ::
    bindingWriteWord (F (k x)) sid ((response x).take (packetCode (F (k x))).width) (digest x))
    (cap x) routedInstall
  have hInstall : IsOraclePPTOn i encBool install :=
    networkWord_ppt D sid external encBool _ _ _ (bitsCons (const true) (bitsCons (const true) req))
      hcap routedInstall_ppt
  let p := fst i encBool
  let ok := snd i encBool
  have hFinish := receiverKeysFinishWord_ppt ws (hk.comp p) (hcore.comp p) (hst.comp p) (hbox.comp p)
    (hs.comp p) (hf.comp p) ok
  let fin (x : X) (ok : Bool) :=
    receiverKeysFinishWord (D (k x)) (core x) (stable x) (box x) (seed x) (response x) ok
  exact (hInstall.map_with (f := fin) hFinish).of_eq fun x => by simp only [map_eq_pure_bind,fin,install]
theorem receiverKeysProgram_ppt
    (w : FieldWidths F D T) (ws : WidthFields F T D H tail) (wa : LocalWidths F)
    (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    (hk : ComputableInPolyTime k i encUnary) (hcap : ComputableInPolyTime cap i encUnary)
    (hkeys : ComputableInPolyTime keys i encBits) (hl : ComputableInPolyTime labels i encBits)
    (hsalt : ComputableInPolyTime salt i encBits) (h0 : ComputableInPolyTime d0 i encBits)
    (h1 : ComputableInPolyTime d1 i encBits) (hcoins : ComputableInPolyTime coins i encBits)
    (hh : ComputableInPolyTime digest i encBits) (hcore : ComputableInPolyTime core i encBits)
    (hst : ComputableInPolyTime stable i encBits) (hbox : ComputableInPolyTime box i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => receiverKeysProgram D sid external R A B I d (k x) (cap x) (keys x) (labels x) (salt x)
        (d0 x) (d1 x) (coins x) (digest x) (core x) (stable x) (box x)) := by
  let Op := DeviceOperation ⊕ (imported D sid external).Channel
  let E₁ := encProd i encBits
  let E₂ := encProd E₁ encBits
  let E₃ := encProd E₂ encBits
  let p₁ := fst i encBits
  let p₂ := fst E₁ encBits
  let s₁ := snd i encBits
  let s₂ := snd E₁ encBits
  have hFirst := firstReplyWord_ppt D sid external R hk hkeys ws.digest
  let seedPhase (x : X × List Bool) := challengeReplyWord D sid external d (k x.1) (x.2 ++ digest x.1)
  have hSeed : IsOraclePPTOn E₁ encBits seedPhase :=
    challengeReplyWord_ppt D sid external R d (hk.comp p₁) (bitsAppend s₁ (hh.comp p₁)) ws.seed hv hd
  let opp := oppositeStage (Op := Op) D (i := E₁) (fun x => k x.1) (hk.comp p₁) ws.checks
  let resp (x : (X × List Bool) × List Bool) := responseWord D sid external R A B I (k x.1.1)
    (keys x.1.1) (labels x.1.1) x.1.2 (salt x.1.1) (d0 x.1.1) (d1 x.1.1) (coins x.1.1) x.2
  let p := p₁.comp p₂
  have hResp : IsOraclePPTOn E₂ encBits resp := responseWord_ppt D sid external R A B I w wa
    (hk.comp p) (hkeys.comp p) (hl.comp p) (s₁.comp p₂) (hsalt.comp p) (h0.comp p) (h1.comp p)
    (hcoins.comp p) s₂
  let p₃ := fst E₂ encBits
  let f₃ := snd E₂ encBits
  let root := p.comp p₃
  let afterResponse (x : (X × List Bool) × List Bool) (f : List Bool) := do
    let ok ← networkWord D sid external (true :: true ::
      bindingWriteWord (F (k x.1.1)) sid (f.take (packetCode (F (k x.1.1))).width) (digest x.1.1))
      (cap x.1.1) routedInstall
    pure (receiverKeysFinishWord (D (k x.1.1)) (core x.1.1) (stable x.1.1) (box x.1.1) x.1.2 f ok)
  have hFin : IsOraclePPTOn E₃ encBits (fun x => afterResponse x.1 x.2) :=
    receiverCommit_ppt D sid external ws (hk.comp root) (hcap.comp root) R.addressWidth R.answerWidth
      (hh.comp root) (hcore.comp root) (hst.comp root) (hbox.comp root) ((s₁.comp p₂).comp p₃) f₃
  let afterOpp (x : X × List Bool) o := resp (x,o) >>= fun f => afterResponse (x,o) f
  let afterSeed (x : X × List Bool) := opp.run x >>= afterOpp x
  have hAfterOpp := hResp.bind_with (second := afterResponse) hFin
  have hAfterSeed := opp.ppt.bind_with (second := afterOpp) hAfterOpp
  let afterFirst (x : X) (h : List Bool) := seedPhase (x,h) >>= fun seed => afterSeed (x,seed)
  have hPrep : ComputableInPolyTime (fun x : (X × List Bool) × List Bool => (x.1.1,x.2))
      E₂ E₁ := by unfold E₂ E₁; fun_prop
  have hNext : IsOraclePPTOn E₂ encBits (fun x => afterSeed (x.1.1,x.2)) :=
    hAfterSeed.preprocess hPrep
  have hAfterFirst : IsOraclePPTOn E₁ encBits (fun x => afterFirst x.1 x.2) :=
    IsOraclePPTOn.bind_with (first := seedPhase) (second := fun (x : X × List Bool) (s : List Bool) => afterSeed (x.1,s))
      hSeed hNext
  exact (hFirst.bind_with (second := afterFirst) hAfterFirst).of_eq fun x => by
    simp only [receiverKeysProgram,afterFirst,seedPhase,afterSeed,afterOpp,afterResponse,opp,oppositeStage,
      resp]

end QromOT.BatchOT.Global.SimQPTExplicit
