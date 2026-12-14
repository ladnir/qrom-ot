import EchoOT.BatchOT.Global.M6DeckViewFields
import EchoOT.BatchOT.Global.M6PassiveQPTTags

/-! # Projecting the simulator's passive coins -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace EchoOT.BatchOT.Global.M6PassiveQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open M6HonestQPTSparse M6HonestQPTRecord M6HonestQPTSender
open M6NetworkPorts M6NetworkCodecs M6HonestQPTState M6HonestQPTField M6HonestQPTReadWord
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTTags (CheckIndex tagVector)
open M6HonestQPTFirst (LocalWidths)

variable {Sid : Type} [Session Sid] {sid : Sid} {X : Type} {enc : X ↪ List Bool}
  {F : ℕ → Params} {k : X → ℕ} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

open M6FixedCodec M6PartyUniform M6Rows M6HonestQPTFrame
open Compact.PassiveReduction EchoOT.BatchOTq.Receiver.Rows
open M6SimQPT (nonce both fresh checks)
open EchoOT.BatchOTq.Passive M6Private
variable {hide : ∀ k, RowHiding (F k)} {c : ∀ x, PassiveCoins (hide (k x))}


variable {tail : ∀ j, BitCode (hide j).Tail}

structure FreshFields (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k))
    (tail : ∀ j, BitCode (hide j).Tail) (enc : X ↪ List Bool) (k : X → ℕ)
    (c : ∀ x, PassiveCoins (hide (k x))) : Prop where
  flight : ComputableInPolyTime (fun x => word (flight1Code (F (k x))) (firstFlight (c x).n)) enc encBits
  outSeed : ComputableInPolyTime (fun x => word (D (k x)).outSeed (c x).ab) enc encBits
  sender : ComputableInPolyTime (fun x => word (sendCoins (F (k x)) (T (k x))) (c x).sc) enc encBits
  tails : ComputableInPolyTime (fun x => word (rows (F (k x)) (both (tail (k x)))) (c x).tl) enc encBits
  tags : ComputableInPolyTime (fun x => word
    (checks (F (k x)) (D (k x)) (both zmod2Code)) (c x).W) enc encBits

theorem freshFields (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (ht : HasWidth tail)
    (hc : ComputableInPolyTime (fun x => word
      (fresh (F (k x)) (T (k x)) (D (k x)) (tail (k x))) (c x)) enc encBits) :
    FreshFields D T tail enc k c := by
  have hw : HasWidth (fun j => rows (F j) (both (tail j))) := width_pi (width_pi ht (const 2)) w.rows
  simp only [fresh,word_transfer,Equiv.coe_fn_mk,M6PartyUniform.word_prod] at hc
  obtain ⟨hn,h₁⟩ := splitAppend (by simp only [length_word]; exact (nonceWidth w).comp hk) hc
  obtain ⟨_,h₂⟩ := splitAppend (by simp only [length_word]; exact w.seed.comp hk) h₁
  obtain ⟨ab,h₃⟩ := splitAppend (by simp only [length_word]; exact w.outSeed.comp hk) h₂
  obtain ⟨sc,h₄⟩ := splitAppend (by simp only [length_word]; exact (sendTape_width w).comp hk) h₃
  obtain ⟨tl,tg⟩ := splitAppend (by simp only [length_word]; exact hw.comp hk) h₄
  exact ⟨nonce_flight w hk hn, ab, sc, tl, tg⟩

end EchoOT.BatchOT.Global.M6PassiveQPT
