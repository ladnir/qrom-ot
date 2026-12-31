import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.WarmSlots

/-! # Completing the flight prefix after a receiver delivery -/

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

variable {P : Params}

def success (y : Warm P) : PassiveExchange.Prefix P :=
  ⟨y.view.f1,y.view.h,y.view.ρ,(y.view.L,y.view.tg)⟩

theorem Slots.prefix (h : Slots D enc k y)
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => word (flight1Code (F (k x))) (y x).view.f1) enc encBits ∧
    ComputableInPolyTime (fun x => word (SimQPT.digestCode (F (k x))) (y x).view.h) enc encBits ∧
    ComputableInPolyTime (fun x => word (F (k x)).seedCode (y x).view.ρ) enc encBits ∧
    ComputableInPolyTime (fun x => word (flight4 (F (k x)) (D (k x)))
      ((y x).view.L,(y x).view.tg)) enc encBits := by
  have hv := h.view
  simp only [warmViewWord,List.append_assoc] at hv
  have hw : HasWidth (fun j => tagVector (F j) (D j)) := width_pi (width_pi (const _) (const 2)) w.checks
  obtain ⟨f,rest⟩ := splitAppend (by simp only [length_word]; exact (flight1_width w).comp hk) hv
  obtain ⟨p,rest⟩ := splitAppend (by simp only [length_word]; exact (packet_width w).comp hk) rest
  obtain ⟨d,rest⟩ := splitAppend (by simp only [length_word]; exact w.digest.comp hk) rest
  obtain ⟨s,rest⟩ := splitAppend (by simp only [length_word]; exact w.seed.comp hk) rest
  obtain ⟨t,_⟩ := splitAppend (by simp only [length_word]; exact hw.comp hk) rest
  exact ⟨f,d,s,(bitsAppend p t).of_enc_eq fun x => congrArg encBits (CertifiedPartyUniform.word_prod _ _ _)⟩

theorem Slots.advance (h : Slots D enc k y)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x)))
      (nextPrefix true (y x)).2) enc encBits := by
  obtain ⟨_,_,h3,h4⟩ := h.prefix w hk
  have hw := (uniform_flight w v).width.comp hk
  have r := tag_ppt (const (tagWord (2 : Fin 6))) (const []) ((uniform_rPhase w v).width.comp hk)
  have out3 := bitsAppend (const [true]) (tag_ppt (const (tagWord (2 : Fin 6))) h3 hw)
  have out4 := bitsAppend (const [true]) (tag_ppt (const (tagWord (3 : Fin 6))) h4 hw)
  have front := bitsAppend (bitsAppend (bitsAppend (bitsAppend h.view h.corr) h.pad) h.σ) h.msgs
  have core := bitsAppend (bitsAppend front r) (const (word sPhase .wait5))
  refine (bitsAppend (bitsAppend core out3) out4).of_enc_eq ?_
  intro x
  rw [word_honestWarm]
  simp only [nextPrefix,ite_true,warmRPhase_word,warmRTag,warmRBody,senderOptionSome,
    warmFlightWord,warmFlightPayload,warmFlightTag]
  rfl

end QromOT.BatchOT.Global.CertifiedPrivate
