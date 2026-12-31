import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.Fetch
import QromOT.Efficiency.Reduction.Codec.WarmView
import QromOT.Efficiency.Reduction.Codec.WarmFlight

/-! # Projections from the private state and prefix test -/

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

structure Slots (D : ∀ k, Fields (F k)) (enc : X ↪ List Bool) (k : X → ℕ)
    (y : ∀ x, Warm (F (k x))) : Prop where
  view : ComputableInPolyTime (fun x => word (SimQPT.view (F (k x)) (D (k x))) (y x).view) enc encBits
  corr : ComputableInPolyTime (fun x => word (option (choice (F (k x)))) (y x).corr) enc encBits
  pad : ComputableInPolyTime (fun x => word (option (pairs (F (k x)) (D (k x)))) (y x).pad) enc encBits
  σ : ComputableInPolyTime (fun x => word (option (choice (F (k x)))) (y x).σ) enc encBits
  msgs : ComputableInPolyTime (fun x => word (option (pairs (F (k x)) (D (k x)))) (y x).msgs) enc encBits
  rph : ComputableInPolyTime (fun x => word (rPhase (F (k x)) (D (k x))) (y x).rph) enc encBits
  sph : ComputableInPolyTime (fun x => word (sPhase) (y x).sph) enc encBits
  rout : ComputableInPolyTime (fun x => word (option (SimQPT.flight (F (k x)) (D (k x)))) (y x).rout) enc encBits
  sout : ComputableInPolyTime (fun x => word (option (SimQPT.flight (F (k x)) (D (k x)))) (y x).sout) enc encBits

theorem slots (w : FieldWidths F D T) (v : FieldValidity F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (hy : ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (y x)) enc encBits) :
    Slots D enc k y := by
  simp only [word_honestWarm,List.append_assoc] at hy
  obtain ⟨h0,rest⟩ := splitAppend (by simp only [length_word]; exact (uniform_view w v).width.comp hk) hy
  obtain ⟨h1,rest⟩ := splitAppend (by simp only [length_word]; exact (width_option (choices_width w)).comp hk) rest
  obtain ⟨h2,rest⟩ := splitAppend (by simp only [length_word]; exact (width_option (pairs_width w)).comp hk) rest
  obtain ⟨h3,rest⟩ := splitAppend (by simp only [length_word]; exact (width_option (choices_width w)).comp hk) rest
  obtain ⟨h4,rest⟩ := splitAppend (by simp only [length_word]; exact (width_option (pairs_width w)).comp hk) rest
  obtain ⟨h5,rest⟩ := splitAppend (by simp only [length_word]; exact (uniform_rPhase w v).width.comp hk) rest
  obtain ⟨h6,rest⟩ := splitAppend (by simp only [length_word]; exact const _) rest
  obtain ⟨h7,rest⟩ := splitAppend (by simp only [length_word]; exact (width_option (uniform_flight w v).width).comp hk) rest
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,rest⟩

theorem Slots.hit (h : Slots D enc k y) :
    ComputableInPolyTime (fun x => hasPrefix (y x)) enc encBool := by
  have hr := decide_eq' (encB := encBits) (bitsTakeWithInput h.rph (const 3))
    (const (tagWord (0 : Fin 6)))
  have hs := decide_eq' (encB := encBits) h.sph (const (word sPhase .wait1))
  refine (hr.ite hs (const false)).of_enc_eq ?_
  intro x
  rw [warmRPhaseTag]
  have inj : Function.Injective (tagWord (t := 6)) := by decide
  simp only [hasPrefix,inj.eq_iff,Function.Embedding.apply_eq_iff_eq]
  cases (y x).rph <;> cases (y x).sph <;> rfl

end QromOT.BatchOT.Global.CertifiedPrivate
