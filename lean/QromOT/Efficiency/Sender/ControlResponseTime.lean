import QromOT.Efficiency.Sender.ControlResponse

/-! # Time for the corrupt-sender response -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

variable (T : ∀ k, TapeFields (F k)) (draw : Decide D sid external)

theorem respond_lift (W : WidthFields F T D H tl) (hd : DrawPPT D sid external draw)
    {cap : X → ℕ} {dig f : X → Word}
    (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime cap e encUnary)
    (hs : ComputableInPolyTime s e encBits) (hg : ComputableInPolyTime dig e encBits)
    (hf : ComputableInPolyTime f e encBits) :
    IsOraclePPTOn e encBits (fun x => respond D sid external T draw (k x) (cap x) (s x) (dig x) (f x)) := by
  let hready := networkWord_ppt D sid external encBool _ _ _ (const [true,false,false,false]) hc
    (routedReady_ppt false)
  let hkey := (project W hk hs).2.1
  let hdraw := hd.preprocess (hk.prod (hc.prod (hg.prod (hkey.prod hf))))
  unfold respond
  refine IsOraclePPTOn.bind_with hready ?_
  let p := ComputableInPolyTime.fst e encBool
  refine IsOraclePPTOn.ite (condition := fun x : X × Bool => x.2) (ComputableInPolyTime.snd e encBool) ?_ ?_
  · refine IsOraclePPTOn.bind_with (hdraw.preprocess p) ?_
    let q := ComputableInPolyTime.fst (encProd e encBool) encBits
    let r := ComputableInPolyTime.snd (encProd e encBool) encBits
    refine IsOraclePPTOn.ite (condition := fun x : (X × Bool) × Word => x.2.headD false)
      ((headD false).comp r) ?_ ?_
    · exact (finish_lift W (hk.comp (p.comp q)) (hs.comp (p.comp q)) r).isOraclePPTOn
    · have habort := networkWord_ppt D sid external encUnit _ _ _ (const [true,false,false,true])
        (hc.comp (p.comp q)) (const ())
      refine IsOraclePPTOn.bind_with habort ?_
      exact ((done_lift W hk hs).comp (p.comp (q.comp (ComputableInPolyTime.fst _ encUnit)))).isOraclePPTOn
  · exact ((bitsAppend ((bitsReplicate false).comp ((replyWidth W).comp hk)) hs).comp p).isOraclePPTOn

end QromOT.BatchOT.Global.CertifiedSenderControl
