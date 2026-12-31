import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.Advance

/-! # Installing the Fiat–Shamir patch after a successful prefix -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedPrivate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open HonestQPTSparse HonestQPTRecord HonestQPTSender
open CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTField HonestQPTReadWord
open HonestQPTFrame (FieldWidths)
open HonestQPTTags (CheckIndex tagVector)
open HonestQPTFirst (LocalWidths)

variable {Sid : Type} [Session Sid] {sid : Sid} {X : Type} {enc : X ↪ List Bool}
  {F : ℕ → Params} {k : X → ℕ} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

open CertifiedFixedCodec CertifiedPartyUniform CertifiedRows HonestQPTFrame
open Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open SimQPT (nonce both)
variable {hide : ∀ k, RowHiding (F k)} {c : ∀ x, Coins (hide (k x))}

open private uniform_view uniform_rPhase uniform_flight from QromOT.Efficiency.Reduction.Codec.HonestUniform
open HonestQPTTags (tagVector)

variable {y : ∀ x, Warm (F (k x))}

open FS

theorem front_ppt
    {f : ∀ x, PassiveReads.Small (F (k x))}
    (hh : ComputableInPolyTime (fun x => word (prefixPatch (F (k x))) (f x).hashes) enc encBits)
    (hp : ComputableInPolyTime (fun x => word (option (prefixRecord (F (k x)) (D (k x))))
      (f x).prefixData) enc encBits)
    (ht : ComputableInPolyTime (fun x => word prefixStage (f x).stage) enc encBits)
    (hs : ComputableInPolyTime (fun x => word (option (message (F (k x)) (D (k x))))
      (f x).fromSender) enc encBits)
    (hr : ComputableInPolyTime (fun x => word (option (message (F (k x)) (D (k x))))
      (f x).fromReceiver) enc encBits) :
    ComputableInPolyTime (fun x => word (passiveFront (F (k x)) (D (k x))) (some (f x))) enc encBits := by
  refine (bitsAppend (const [true]) (bitsAppend hh (bitsAppend hp
    (bitsAppend ht (bitsAppend hs hr))))).of_enc_eq ?_
  intro x
  simp only [passiveFront,senderOptionSome,word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod]
  rfl

variable {P : Params}

def after (t : FixedTables.Tables P) (hit : Bool) (s : Warm P) :=
  PassiveReads.smallAt (t.first,(),t.challenge) (nextPrefix hit s).1

theorem Reader.front (r : Reader sid enc k tab)
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime (fun j => GlobalLayout.addressBits (F j) Sid) encUnary encUnary)
    {hit : X → Bool} (hb : ComputableInPolyTime hit enc encBool)
    (h : Slots D enc k y) :
    ComputableInPolyTime (fun x => word (passiveFront (F (k x)) (D (k x)))
      (some (after (tab x sid) (hit x) (y x)))) enc encBits := by
  obtain ⟨hf,hd,hs,h4⟩ := h.prefix w hk
  have hh := fixedRead_ppt sid .first r.ppt
    (show ComputableInPolyTime (fun x : X => x) enc enc from by fun_prop)
    (ha.comp hk) (w.digest.comp hk) hf
  have hh' : ComputableInPolyTime (fun x => word (SimQPT.digestCode (F (k x)))
      ((tab x sid).first (y x).view.f1)) enc encBits :=
    hh.of_enc_eq fun x => congrArg encBits (fixedFirst_exact sid r.run x (tab x) (r.exactEval x) _).symm
  have hpatch := bitsAppend (const [true]) (bitsAppend (bitsAppend hh' hd) hs)
  have hpre := bitsAppend (const [true]) (bitsAppend hf (bitsAppend hd (bitsAppend hs h4)))
  have dig : HasWidth (fun j => SimQPT.digestCode (F j)) := w.digest
  have h0 := (bitsReplicate false).comp
    ((width_option (width_prod (width_prod dig dig) w.seed)).comp hk)
  have hw : HasWidth (fun j => prefixRecord (F j) (D j)) :=
    width_prod (flight1_width w) (width_prod dig (width_prod w.seed (flight4_width w)))
  have h1 := (bitsReplicate false).comp ((width_option hw).comp hk)
  have hn := (bitsReplicate false).comp ((width_option (message_width w)).comp hk)
  apply front_ppt (f := fun x => after (tab x sid) (hit x) (y x))
  · refine (hb.ite hpatch h0).of_enc_eq ?_
    intro x
    cases hit x <;> simp only [after,nextPrefix,PassiveReads.smallAt,prefixPatch,senderOptionSome,
      word_option_none,CertifiedPartyUniform.word_prod,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  · refine (hb.ite hpre h1).of_enc_eq ?_
    intro x
    cases hit x <;> simp only [after,nextPrefix,PassiveReads.smallAt,senderOptionSome,
      word_option_none,ite_true,Bool.false_eq_true,ite_false]
    · rfl
    · simp only [prefixRecord,word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod]
      rfl
  · refine (const (encOut := encBits) (word prefixStage .keys)).of_enc_eq ?_
    intro x
    cases hit x <;> rfl
  all_goals
    refine hn.of_enc_eq ?_
    intro x
    cases hit x <;> simp only [after,nextPrefix,PassiveReads.smallAt,word_option_none,
      ite_true,Bool.false_eq_true,ite_false] <;> rfl

end QromOT.BatchOT.Global.CertifiedPrivate
