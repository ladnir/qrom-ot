import QromOT.Efficiency.Honest.CheckActivation

/-! Uniform evaluation of receiver confirmation and its packed state update. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTReadWord HonestQPTField
open HonestQPTFrame hiding Word
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem checkActivation_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun a => checkActivation sid R A B I sf (k a) (s a)) := by
  let hsr := (sender_width w).comp hk
  let hrv := (recvTape_width w).comp hk
  let hco := unary_add' hsr hrv
  let hph := unary_add' hco ((CertifiedPartyUniform.width_option (choices_width w)).comp hk)
  let hdata := unary_add' ((HonestQPTSender.fromSenderOff_width w).comp hk)
    (ComputableInPolyTime.const 3)
  let hp := (packet_width w).comp hk
  have htag : CertifiedPartyUniform.HasWidth (fun k => tagVector (F k) (D k)) := by
    exact CertifiedPartyUniform.width_pi (CertifiedPartyUniform.width_pi
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)) w.checks
  let ht := htag.comp hk
  have hflight := checkFlight_lift sid R A B I sf w v wa hf hk (slice_lift hs hsr hrv)
    (slice_lift hs (unary_add' hph (ComputableInPolyTime.const 2)) (w.digest.comp hk))
    (slice_lift hs hdata hp) (slice_lift hs (unary_add' hdata hp) ht)
  let p := ComputableInPolyTime.fst input encBits
  let r := ComputableInPolyTime.snd input encBits
  let lab := bitsDropWithInput r (ComputableInPolyTime.const 1)
  let outSeed := w.outSeed.comp hk
  let rep := (realReply_width w).comp (hk.comp p)
  let ph := (phase_width w).comp (hk.comp p)
  let hchoice := unary_add' hco (ComputableInPolyTime.const 1)
  let seed := slice_lift (hs.comp p) ((unary_add' hsr (unary_sub' hrv outSeed)).comp p) (outSeed.comp p)
  let c := slice_lift (hs.comp p) (hchoice.comp p) ((choices_width w).comp (hk.comp p))
  have hm := encodeMessage_ppt w (hk.comp p) (ComputableInPolyTime.const [false,true])
    (correction_lift A B w (hk.comp p) seed c lab)
  have hwait := tag_ppt (ComputableInPolyTime.const [false,true]) lab ph
  have hstate := put_lift (put_lift (hs.comp p) hm
    ((HonestQPTSender.fromReceiverOff_width w).comp (hk.comp p)) rep) hwait (hph.comp p) ph
  have hzero := (bitsReplicate false).comp rep
  have htarget := (CertifiedPartyUniform.width_option (CertifiedPartyUniform.width_pi w.message w.n)).comp (hk.comp p)
  have habort := tag_ppt (ComputableInPolyTime.const [true,true])
    (tag_ppt (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const []) htarget) ph
  exact hflight.map_with (f := fun a z => confirmResult A B (k a) (s a) z)
    (ComputableInPolyTime.ite (branch_lift r) (hm.prod hstate)
      (hzero.prod (put_lift (hs.comp p) habort (hph.comp p) ph)))

end QromOT.BatchOT.Global.HonestQPTTags
