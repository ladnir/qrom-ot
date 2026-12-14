import EchoOT.BatchOT.Global.M6DeckInstall
import EchoOT.BatchOT.Global.M6DeckPrivateReady

/-! # Reassemble the state after the first internal delivery -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace EchoOT.BatchOT.Global.M6Private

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
open M6SimQPT (nonce both)
variable {hide : ∀ k, RowHiding (F k)} {c : ∀ x, Coins (hide (k x))}

open private uniform_view uniform_rPhase uniform_flight from EchoOT.BatchOT.Global.M6FixedCodecHonestUniform
open M6HonestQPTTags (tagVector)

variable {y : ∀ x, Warm (F (k x))}

open FS

variable {matrix : ∀ k, BitCode (F k).RowPub} {tail : ∀ j, BitCode (hide j).Tail}

theorem Reader.finishPrefix (r : Reader sid enc k tab)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hm : UniformCode matrix)
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime (fun j => GlobalLayout.addressBits (F j) Sid) encUnary encUnary)
    {hit : X → Bool} (hb : ComputableInPolyTime hit enc encBool)
    (data : ∀ x, Writes (F (k x)))
    (hd : ComputableInPolyTime (fun x => word (honestWrites (F (k x)) (matrix (k x)))
      (data x)) enc encBits)
    (hy : ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (y x)) enc encBits) :
    ComputableInPolyTime (fun x => word
      (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)))
      (.inr (data x,(nextPrefix (hit x) (y x)).2), some (after (tab x sid) (hit x) (y x))))
      enc encBits := by
  have h := slots w v hk hy
  have hv : ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x)))
      (nextPrefix (hit x) (y x)).2) enc encBits := by
    refine (hb.ite (h.advance w v hk) hy).of_enc_eq ?_
    intro x
    cases hit x <;> rfl
  have wc := (uniform_honestCoins w v htail).width
  have ww := ((uniform_honestWrites w v hm).prod (uniform_honestWarm w v)).width
  have hi := injectRight wc ww hk (fun x => (data x,(nextPrefix (hit x) (y x)).2))
    ((bitsAppend hd hv).of_enc_eq fun x => congrArg encBits (M6PartyUniform.word_prod _ _ _))
  refine (bitsAppend hi (r.front w hk ha hb h)).of_enc_eq ?_
  intro x
  exact congrArg encBits (M6PartyUniform.word_prod _ _ _)

end EchoOT.BatchOT.Global.M6Private
