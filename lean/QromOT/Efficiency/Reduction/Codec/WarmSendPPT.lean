import QromOT.Efficiency.Reduction.Codec.WarmStepFields

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTField (Algebra)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem warmDrawOpt_lift {X : Type} {i : X ↪ Word} {draw : X → ProbComp Word} {slot : X → Word}
    (hd : IsPPTOn i encBits draw) (hs : ComputableInPolyTime slot i encBits) :
    IsPPTOn i encBits (fun x => warmDrawOpt (draw x) (slot x)) :=
  IsPPTOn.cond ((headD false (encA := encBool)).comp hs)
    (bitsDropWithInput hs (const 1)).isPPTOn hd

theorem warmSendWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {s : X → WarmWords}
    {drawPairs : X → ProbComp Word} {msg : X → Word}
    (A : Algebra F D) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary) (hs : WarmWordPPT i s)
    (hm : ComputableInPolyTime msg i encBits) (hd : IsPPTOn i encBits drawPairs) :
    IsPPTOn i (encProd encBits encBits)
      (fun x => warmSendWord A (k x) (drawPairs x) (s x) (msg x)) := by
  let widths := warmWidths w
  let v := warmView_lift w hk hs.view
  let tag (p : Passive.SPh) (j : Fin 6) :=
    (decide_eq' hs.sPhase (const (word sPhase p))).bool_and' (warmFlightHas_lift j hm)
  let f2 := warmSetSend_lift hs .wait3 (warmFlightPack_lift widths hk 1 v.dg)
  let f4 := warmSetSend_lift hs .wait5 (warmFlightPack_lift widths hk 3 (bitsAppend v.pkt v.tags))
  let guard := (tag .wait5 4).bool_and' ((headD false (encA := encBool)).comp hs.msgs)
  let c := slice_lift hm (unary_add' (const 4) (w.outSeed.comp hk)) ((choices_width w).comp hk)
  let p := fst i encBits
  let draw := snd i encBits
  let r := hs.comp p
  let pad := bitsCons (const true) draw
  have hp : WarmWordPPT (encProd i encBits) (fun x : X × Word => {s x.1 with pad := true :: x.2}) :=
    ⟨r.view,r.corr,pad,r.choice,r.msgs,r.rPhase,r.sPhase,r.rOut,r.sOut⟩
  let payload := warmCipherWord_lift A w (hk.comp p) (bitsDropWithInput r.msgs (const 1)) draw (c.comp p)
  let f6 := warmSetSend_lift hp .done
    (warmFlightPack_lift widths (hk.comp p) 5 (bitsAppend (v.outSalt.comp p) payload))
  have hsix := (warmDrawOpt_lift hd hs.pad).map_with (f := fun a p =>
    warmSetSend {s a with pad := true :: p} .done
      (warmFlightPack (D (k a)) 5 (warmViewOutSalt (D (k a)) (s a).view ++
        warmCipherWord A (k a) ((s a).msgs.drop 1) p
          (slice (msg a) (4 + (D (k a)).outSeed.width) (choice (F (k a))).width)))) f6
  refine (IsPPTOn.cond (tag .wait1 0) f2.isPPTOn (IsPPTOn.cond (tag .wait3 2) f4.isPPTOn
    (IsPPTOn.cond guard hsix (warmIdle_lift widths hk hs).isPPTOn))).congr fun x => ?_
  simp only [warmSendWord,Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,and_assoc,← bind_pure_comp]

end QromOT.BatchOT.Global.CertifiedFixedCodec
