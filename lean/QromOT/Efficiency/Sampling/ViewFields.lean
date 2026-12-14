import QromOT.Efficiency.Sampling.PrivateLabels
import QromOT.Efficiency.Sampling.PrivatePads
import QromOT.Efficiency.Reduction.Codec.SenderRows

/-! # The private fields used to build the initial transcript -/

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

theorem nonce_flight (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    {n : ∀ x, FirstNonce (F (k x))}
    (hn : ComputableInPolyTime (fun x => word (nonce (F (k x))) (n x)) enc encBits) :
    ComputableInPolyTime (fun x => word (flight1Code (F (k x))) (firstFlight (n x))) enc encBits := by
  let p := fst enc encUnary
  let a := w.key.comp (hk.comp p)
  let b := unary_mul' (const 2) (w.pad.comp (hk.comp p))
  let row := unary_add' a (unary_add' b b)
  have h := bitsTakeWithInput (slice_lift (hn.comp p) (unary_mul' (snd enc encUnary) row) row)
    (unary_add' a b)
  exact SimQPT.packed_vector_ppt (fun x => (F (k x)).keyCode.prod (both (F (k x)).padCode))
    (fun x i => firstFlight (n x) ((F (k x)).rowEnum.symm i))
    (w.rows.comp hk) _ h (fun x i => nonceKeys_word _ _ _)

structure ViewFields (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k))
    (enc : X ↪ List Bool) (k : X → ℕ) (c : ∀ x, Coins (hide (k x))) : Prop where
  flight : ComputableInPolyTime (fun x => word (flight1Code (F (k x))) (firstFlight (c x).n)) enc encBits
  bits : ComputableInPolyTime (fun x => word (rows (F (k x)) zmod2Code) (c x).b) enc encBits
  seed : ComputableInPolyTime (fun x => word (F (k x)).seedCode (c x).ρ) enc encBits
  outSeed : ComputableInPolyTime (fun x => word (D (k x)).outSeed (c x).ab) enc encBits
  sender : ComputableInPolyTime (fun x => word (sendCoins (F (k x)) (T (k x))) (c x).sc) enc encBits

theorem viewFields (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    {tail : ∀ j, BitCode (hide j).Tail}
    (hc : ComputableInPolyTime (fun x => word
      (honestCoins (F (k x)) (T (k x)) (D (k x)) (tail (k x))) (c x)) enc encBits) :
    ViewFields D T enc k c := by
  have hb : HasWidth (fun j => rows (F j) zmod2Code) := width_pi (const _) w.rows
  have hkc : HasWidth (fun j => rows (F j) (T j).keygen) := width_pi w.keygen w.rows
  have keys : HasWidth (fun j => rows (F j) (both (F j).keyCode)) := width_pi (width_pi w.key (const 2)) w.rows
  simp only [honestCoins,word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod] at hc
  obtain ⟨hn,h₁⟩ := splitAppend (by simp only [length_word]; exact (nonceWidth w).comp hk) hc
  obtain ⟨bits,h₂⟩ := splitAppend (by simp only [length_word]; exact hb.comp hk) h₁
  obtain ⟨_,h₃⟩ := splitAppend (by simp only [length_word]; exact hkc.comp hk) h₂
  obtain ⟨_,h₄⟩ := splitAppend (by simp only [length_word]; exact keys.comp hk) h₃
  obtain ⟨ρ,h₅⟩ := splitAppend (by simp only [length_word]; exact w.seed.comp hk) h₄
  obtain ⟨ab,h₆⟩ := splitAppend (by simp only [length_word]; exact w.outSeed.comp hk) h₅
  obtain ⟨sc,_⟩ := splitAppend (by simp only [length_word]; exact (sendTape_width w).comp hk) h₆
  exact ⟨nonce_flight w hk hn, bits, ρ, ab, sc⟩

end QromOT.BatchOT.Global.CertifiedPrivate
