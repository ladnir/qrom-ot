import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.ViewTime
import QromOT.Efficiency.Reduction.Codec.WarmPhase

/-! # Assemble the private transcript and initialize both delivery phases -/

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

open private uniform_rPhase uniform_flight from QromOT.Efficiency.Reduction.Codec.HonestUniform

theorem start_ppt (w : FieldWidths F D T) (valid : FieldValidity F D T)
    (hk : ComputableInPolyTime k enc encUnary) (v : ∀ x, KeyView (F (k x)))
    (hv : ComputableInPolyTime (fun x => word (SimQPT.view (F (k x)) (D (k x))) (v x).view) enc encBits ∧
      ComputableInPolyTime (fun x => word (choice (F (k x))) (v x).corr) enc encBits ∧
      ComputableInPolyTime (fun x => word (pairs (F (k x)) (D (k x))) (v x).pads) enc encBits) :
    ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (Warm.start (v x))) enc encBits := by
  have h1 := bitsAppend hv.1 (bitsAppend (const [true]) hv.2.1)
  have h2 := bitsAppend h1 (bitsAppend (const [true]) hv.2.2)
  have h3 := bitsAppend h2 ((bitsReplicate false).comp ((width_option (choices_width w)).comp hk))
  have h4 := bitsAppend h3 ((bitsReplicate false).comp ((width_option (pairs_width w)).comp hk))
  have h5 := bitsAppend h4 (tag_ppt (const (tagWord (0 : Fin 6))) (const [])
    ((uniform_rPhase w valid).width.comp hk))
  have h6 := bitsAppend h5 (const (word sPhase .wait1))
  have h := (bitsReplicate false).comp ((width_option (uniform_flight w valid).width).comp hk)
  refine (bitsAppend (bitsAppend h6 h) h).of_enc_eq ?_
  intro x
  rw [word_honestWarm]
  simp only [Warm.start,senderOptionSome,word_option_none,warmRPhase_word,warmRTag,warmRBody]
  rfl

end QromOT.BatchOT.Global.CertifiedPrivate
