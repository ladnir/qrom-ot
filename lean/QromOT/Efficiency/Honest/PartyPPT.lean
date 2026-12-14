import QromOT.Efficiency.Honest.PartyActivation

/-! Strict polynomial-time direct party inputs, choosing and polling. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTParty

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open HonestQPTField (branch_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k : α → ℕ} {q s : α → Word}

theorem partyReply_width (w : FieldWidths F D T) : CertifiedPartyUniform.HasWidth (fun k => partyReply (F k) (D k)) := by
  apply CertifiedPartyUniform.width_option
  exact CertifiedPartyUniform.width_option (CertifiedPartyUniform.width_pi w.message w.n)

theorem noReply_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => noReply (D (k a))) input encBits :=
  (bitsReplicate false).comp ((partyReply_width w).comp hk)

theorem senderParty_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => senderParty (T (k a)) (D (k a)) (q a) (s a)) input (encProd encBits encBits) := by
  let hi := branch_lift hq
  let hcmd := slice_lift hq (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  let ho := (sendTape_width w).comp hk
  let hsz := ((CertifiedPartyUniform.width_option (pairs_width w)).comp hk)
  let hc := bool_not.comp (branch_lift (slice_lift hs ho (ComputableInPolyTime.const 1)))
  let ht := (decide_eq' hcmd (ComputableInPolyTime.const [false,false])).bool_and' hc
  let hp := tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) ((pairs_width w).comp hk)) hsz
  let hu := put_lift hs hp ho hsz
  exact (noReply_lift w hk).prod (ComputableInPolyTime.ite hi hs (ComputableInPolyTime.ite ht hu hs))

theorem localParty_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hq : ComputableInPolyTime q input encBits) (hs : ComputableInPolyTime s input encBits)
    {c₀ c₁ : α → Bool} (hc₀ : ComputableInPolyTime c₀ input encBool) (hc₁ : ComputableInPolyTime c₁ input encBool) :
    ComputableInPolyTime (fun a => localParty (T (k a)) (D (k a)) (c₀ a) (c₁ a) (q a) (s a))
      input (encProd encBits encBits) := by
  let hi := branch_lift hq
  let hcmd := slice_lift hq (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  let htest (xs : Word) := decide_eq' hcmd (ComputableInPolyTime.const xs)
  let hchoice := unary_add' ((sender_width w).comp hk) ((recvTape_width w).comp hk)
  let hcw := (CertifiedPartyUniform.width_option (choices_width w)).comp hk
  let hcheck := bool_not.comp (branch_lift (slice_lift hs hchoice (ComputableInPolyTime.const 1)))
  let hch := tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) ((choices_width w).comp hk)) hcw
  let hcu := put_lift hs hch hchoice hcw
  let hphase := unary_add' hchoice hcw
  let hdone := decide_eq' (slice_lift hs hphase (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const [true,true])
  let houtput := (CertifiedPartyUniform.width_option (CertifiedPartyUniform.width_pi w.message w.n)).comp hk
  let hres := tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hs (unary_add' hphase (ComputableInPolyTime.const 2)) houtput) ((partyReply_width w).comp hk)
  let hz := noReply_lift w hk
  let hrest := (ComputableInPolyTime.ite hdone hres hz).prod hs
  let hrec := ComputableInPolyTime.ite hc₁ (hz.prod hs)
    (ComputableInPolyTime.ite ((htest [true,false]).bool_and' hcheck) (hz.prod hcu)
      (ComputableInPolyTime.ite (htest [false,true]) hrest (hz.prod hs)))
  let ho := (sendTape_width w).comp hk
  let hsz := ((CertifiedPartyUniform.width_option (pairs_width w)).comp hk)
  let hop := bool_not.comp (branch_lift (slice_lift hs ho (ComputableInPolyTime.const 1)))
  let hp := tag_ppt (ComputableInPolyTime.const [true])
    (slice_lift hq (ComputableInPolyTime.const 3) ((pairs_width w).comp hk)) hsz
  let hu := put_lift hs hp ho hsz
  let hsend := ComputableInPolyTime.ite hc₀ (hz.prod hs)
    (ComputableInPolyTime.ite ((htest [false,false]).bool_and' hop) (hz.prod hu) (hz.prod hs))
  refine (ComputableInPolyTime.ite hi hrec hsend).of_enc_eq ?_
  intro a
  apply congrArg (encProd encBits encBits)
  simp only [localParty,index,command,openChoice,openPairs,choiceOff,recvTapeOff,pairsOff,phaseOff,
    setChoice,setPairs,pollResult,argument,Function.comp_apply,decide_eq_true_eq]
  rfl

end QromOT.BatchOT.Global.HonestQPTParty
