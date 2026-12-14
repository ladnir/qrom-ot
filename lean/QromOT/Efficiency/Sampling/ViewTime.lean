import QromOT.Efficiency.Sampling.ViewFields

/-! # Compiling the passive view from field operations and table reads -/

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

open CertifiedFixed (prepareView)
open HonestQPTTags (tagVector)

theorem Reader.view (r : Reader sid enc k tab)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (h : ViewFields D T enc k c) :
    let v := fun x => prepareView (tab x sid).main (tab x sid).bind (c x)
    ComputableInPolyTime (fun x => word (SimQPT.view (F (k x)) (D (k x))) (v x).view) enc encBits ∧
    ComputableInPolyTime (fun x => word (choice (F (k x))) (v x).corr) enc encBits ∧
    ComputableInPolyTime (fun x => word (pairs (F (k x)) (D (k x))) (v x).pads) enc encBits := by
  have hl := tapeLabels_lift w hk h.sender
  have ho := tapeOutSalt_lift w hk h.sender
  simp only [tapeLabels_exact] at hl
  simp only [tapeOutSalt_exact] at ho
  have hp := r.packet R A B O w wa hk h.sender h.flight
  have hb := fixedRead_ppt sid .bind r.ppt (show ComputableInPolyTime (fun x : X => x) enc enc from by fun_prop)
    (R.addressWidth.comp hk) (w.digest.comp hk) hp
  have hb' : ComputableInPolyTime (fun x => VecWord (F (k x)).wb
      ((tab x sid).bind (Sender.packet (tab x sid).main (c x).sc (firstFlight (c x).n)))) enc encBits :=
    hb.of_enc_eq fun x => congrArg encBits (fixedBind_exact sid r.run x (tab x) (r.exactEval x) _).symm
  have ht := r.tags R A B O I w wa hk h.sender h.seed
  have hw : HasWidth (fun j => tagVector (F j) (D j)) :=
    width_pi (width_pi (const _) (const 2)) w.checks
  obtain ⟨htg,hd⟩ := splitAppend (by simp only [length_word]; exact hw.comp hk) ht
  have hc := labels_ppt (c := fun x => (c x).sc) A w hk hl h.bits hd
  refine ⟨?_,corr_ppt A B w hk h.outSeed hc,r.pads (c := fun x => (c x).sc)
    A B w wa nw R.addressWidth hk h.outSeed hl hd ho⟩
  refine (bitsAppend h.flight (bitsAppend hp (bitsAppend hb' (bitsAppend h.seed
    (bitsAppend htg (bitsAppend h.outSeed ho)))))).of_enc_eq ?_
  intro x
  simp only [prepareView,SimQPT.view,word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod]
  rfl

end QromOT.BatchOT.Global.CertifiedPrivate
