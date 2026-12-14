import QromOT.Efficiency.Reduction.Codec.SenderWords
import QromOT.Efficiency.Simulator.State
import QromOT.Efficiency.Honest.TagCheckRowsPPT
import QromOT.Efficiency.Reduction.Codec.Slices

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CorruptSender
open CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField HonestQPTTags
open HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift slice_lift)
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec (selectPair selectPair_word)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def decisionKey (k j : ℕ) (keys b : Word) : Word :=
  selectPair (T k).keygen.width (tapeRow (SimQPT.both ((T k).keygen)) keys j) (branch b)

theorem decisionKey_exact (k : ℕ) (j : (F k).Row) (b : ZMod 2)
    (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) :
    decisionKey (T := T) k ((F k).rowEnum j).val (word (SimQPT.keyTape (F k) (T k)) keys)
      (word zmod2Code b) = word (T k).keygen (keys (j,b)) := by
  unfold decisionKey
  rw [CertifiedFixedCodec.word_transfer,tapeRow_exact,branch_word]
  exact selectPair_word (T k).keygen (fun a => keys (j,a)) b

theorem decisionKey_lift (w : FieldWidths F D T) {X : Type} {input : X ↪ Word}
    {k j : X → ℕ} {keys b : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hkeys : ComputableInPolyTime keys input encBits) (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun x => decisionKey (T := T) (k x) (j x) (keys x) (b x)) input encBits := by
  have hw := w.keygen.comp hk
  have hy := tapeRow_lift (c := fun k => SimQPT.both ((T k).keygen))
    (CertifiedPartyUniform.width_pi w.keygen (const 2)) hk hj hkeys
  exact slice_lift hy ((branch_lift hb).ite hw (const 0)) hw

def decisionLabel (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (keys b packet shared tweak : Word) : Word :=
  receiverDecodedRow A B k shared (decisionKey (T := T) k j keys b)
    (packetCt (F k) packet j) b (packetOffset (F k) packet b) tweak

theorem decisionLabel_exact (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (j : (F k).Row) (b : ZMod 2) (keys : (F k).Row × ZMod 2 → (F k).KeyCoins)
    (p : (F k).Packet) (V : View (F k)) :
    decisionLabel A B k ((F k).rowEnum j).val (word (SimQPT.keyTape (F k) (T k)) keys)
      (word zmod2Code b) (word (packetCode (F k)) p)
      (mainWord (F k) .setupShared V.shared) (mainWord (F k) .tweakExp V.tweakVal) =
    word (F k).labCode (branchLabel V (Function.curry keys) p j b) := by
  simp only [decisionLabel,decisionKey_exact,packetCt_exact,packetOffset_exact,
    receiverDecodedRow,B.decrypt_exact,B.tweak_exact,addMasked_word,branchLabel,Function.curry]

theorem decisionLabel_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {keys b packet shared tweak : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hkeys : ComputableInPolyTime keys input encBits) (hb : ComputableInPolyTime b input encBits)
    (hp : ComputableInPolyTime packet input encBits) (hs : ComputableInPolyTime shared input encBits)
    (ht : ComputableInPolyTime tweak input encBits) :
    ComputableInPolyTime (fun x => decisionLabel A B (k x) (j x) (keys x) (b x) (packet x) (shared x) (tweak x))
      input encBits :=
  receiverDecodedRow_lift A B hk hs (decisionKey_lift w hk hj hkeys hb)
    (packetCt_lift w hk hj hp) hb (packetOffset_lift w hk hp hb) ht

def decisionDiff (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (keys packet shared tweak : Word) : Word :=
  A.labAdd.run (k,decisionLabel A B k j keys [true] packet shared tweak,
    decisionLabel A B k j keys [false] packet shared tweak)

theorem decisionDiff_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (j : (F k).Row) (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) (p : (F k).Packet) (V : View (F k)) :
    decisionDiff A B k ((F k).rowEnum j).val (word (SimQPT.keyTape (F k) (T k)) keys)
      (word (packetCode (F k)) p) (mainWord (F k) .setupShared V.shared)
      (mainWord (F k) .tweakExp V.tweakVal) = word (F k).labCode (diff V (Function.curry keys) p j) := by
  have h0 : [false] = word zmod2Code 0 := rfl
  have h1 : [true] = word zmod2Code 1 := rfl
  rw [decisionDiff,h0,h1,decisionLabel_exact A B k j 1 keys p V,decisionLabel_exact A B k j 0 keys p V]
  simp only [A.labAdd.exact,diff,sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (add_self_eq_zero_of_zmod2 (branchLabel V (Function.curry keys) p j 0))]

end QromOT.BatchOT.Global.SimQPTExplicit
