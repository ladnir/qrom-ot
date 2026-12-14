import QromOT.Efficiency.Reduction.Codec.WarmWidths
import QromOT.Efficiency.Reduction.Codec.WarmPhase
import QromOT.Efficiency.Reduction.Codec.Party

/-! The fixed-width, warm part of a passive party activation. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform HonestQPTFrame
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def warmPartyWord (D : Fields P) (req st : Word) : Word × Word :=
  let s := WarmWords.read D st
  let cmd := slice req 1 2
  let phase := s.rPhase.take 3
  let no := List.replicate (partyReply P D).width false
  if req.headD false then
    if cmd = tagWord (1 : Fin 3) ∧ s.choice.headD false = false then
      (no,{s with choice := true :: slice req 3 (choice P).width}.pack)
    else if cmd = tagWord (2 : Fin 3) then
      if phase = tagWord (4 : Fin 6) then
        (true :: true :: slice s.rPhase 3 (output P D).width,st)
      else if phase = tagWord (5 : Fin 6) then
        (true :: false :: List.replicate (output P D).width false,st)
      else (no,st)
    else (no,st)
  else if cmd = tagWord (0 : Fin 3) ∧ s.msgs.headD false = false then
    (no,{s with msgs := true :: slice req 3 (pairs P D).width}.pack)
  else (no,st)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, HonestQPTState.TapeFields (F k)}

theorem warmPartyWord_lift {X : Type} {enc : X ↪ Word} {k : X → ℕ} {req st : X → Word}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hq : ComputableInPolyTime req enc encBits) (hs : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun x => warmPartyWord (D (k x)) (req x) (st x)) enc
      (encProd encBits encBits) := by
  let s x := WarmWords.read (D (k x)) (st x)
  have H : WarmWordPPT enc s := warmRead_lift w hk hs
  have out : HasWidth (fun k => output (F k) (D k)) := width_pi w.message w.n
  have pairsW : HasWidth (fun k => pairs (F k) (D k)) := width_pi (width_pi w.message (const 2)) w.n
  have reply : HasWidth (fun k => partyReply (F k) (D k)) := by
    simpa only [HasWidth,partyReply_width] using unary_add' (const 2) (unary_mul' w.n w.message)
  let no := (bitsReplicate false).comp (reply.comp hk)
  let idle := no.prod hs
  have hd : ComputableInPolyTime (fun l : Word => l.headD false) encBits encBool := headD false
  let rd := hd.comp hq
  let tag := slice_lift hq (const 1) (const 2)
  let cmd (j : Fin 3) : ComputableInPolyTime (fun x => decide (slice (req x) 1 2 = tagWord j)) enc encBool := decide_eq' tag (const (tagWord j))
  let rh := bitsTakeWithInput H.rPhase (const 3)
  let phase (j : Fin 6) : ComputableInPolyTime (fun x => decide ((s x).rPhase.take 3 = tagWord j)) enc encBool := decide_eq' rh (const (tagWord j))
  let freeChoice := decide_eq' (hd.comp H.choice) (const false)
  let freeMsgs := decide_eq' (hd.comp H.msgs) (const false)
  let a := bitsCons (const true) (slice_lift hq (const 3) ((choices_width w).comp hk))
  let b := bitsCons (const true) (slice_lift hq (const 3) (pairsW.comp hk))
  have hChoice : WarmWordPPT enc (fun x => {s x with choice := true :: slice (req x) 3 (choice (F (k x))).width}) :=
    ⟨H.view,H.corr,H.pad,a,H.msgs,H.rPhase,H.sPhase,H.rOut,H.sOut⟩
  have hMsgs : WarmWordPPT enc (fun x => {s x with msgs := true :: slice (req x) 3 (pairs (F (k x)) (D (k x))).width}) :=
    ⟨H.view,H.corr,H.pad,H.choice,b,H.rPhase,H.sPhase,H.rOut,H.sOut⟩
  let done := (bitsCons (const true) (bitsCons (const true)
    (slice_lift H.rPhase (const 3) (out.comp hk)))).prod hs
  let abort := (bitsCons (const true) (bitsCons (const false)
    ((bitsReplicate false).comp (out.comp hk)))).prod hs
  refine (rd.ite (((cmd 1).bool_and' freeChoice).ite (no.prod hChoice.pack)
    ((cmd 2).ite ((phase 4).ite done ((phase 5).ite abort idle)) idle))
    (((cmd 0).bool_and' freeMsgs).ite (no.prod hMsgs.pack) idle)).of_enc_eq ?_
  intro x
  simp only [warmPartyWord,s,decide_eq_true_eq,Bool.and_eq_true, Function.comp_apply]

end QromOT.BatchOT.Global.CertifiedFixedCodec
