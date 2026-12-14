import QromOT.Efficiency.Honest.TapePPT
import QromOT.Efficiency.Reduction.Codec.LabelReads
import QromOT.Efficiency.Reduction.Codec.Slices

/-! Label extraction reuses each fixed-bank setup answer across the row loop. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (slice slice_lift FieldWidths tapeRow tapeRow_exact tapeRow_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def packedLabel (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (setup tweak keys cts branches offsets : Word) : Word :=
  let b := slice branches j 1
  receiverDecodedRow A B k setup (tapeRow (T k).keygen keys j)
    (tapeRow (F k).rowCtCode cts j) b
    (selectPair (F k).offsetCode.width offsets (branch b)) tweak

theorem packedLabel_lift {X : Type} {i : X ↪ Word} {k j : X → ℕ}
    {setup tweak keys cts branches offsets : X → Word}
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hs : ComputableInPolyTime setup i encBits) (ht : ComputableInPolyTime tweak i encBits)
    (hkey : ComputableInPolyTime keys i encBits) (hct : ComputableInPolyTime cts i encBits)
    (hb : ComputableInPolyTime branches i encBits) (ho : ComputableInPolyTime offsets i encBits) :
    ComputableInPolyTime (fun x => packedLabel A B (k x) (j x) (setup x) (tweak x)
      (keys x) (cts x) (branches x) (offsets x)) i encBits := by
  let b := slice_lift hb hj (const 1)
  exact receiverDecodedRow_lift A B hk hs (tapeRow_lift w.keygen hk hj hkey)
    (tapeRow_lift w.rowCt hk hj hct) b
    (slice_lift ho ((branch_lift b).ite (w.offset.comp hk) (const 0)) (w.offset.comp hk)) ht

theorem packedLabel_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (r : RecvCoins (F k)) (p : (F k).Packet) (j : (F k).Row)
    (setup tweak : Word) :
    packedLabel A B k ((F k).rowEnum j).val setup tweak
      (word (rows (F k) (T k).keygen) r.key) (word (rows (F k) (F k).rowCtCode) p.2.2.2)
      (word (rows (F k) zmod2Code) r.b)
      (word (F k).offsetCode p.2.1 ++ word (F k).offsetCode p.2.2.1) =
    receiverDecodedRow A B k setup (word (T k).keygen (r.key j))
      (word (F k).rowCtCode (p.2.2.2 j)) (word zmod2Code (r.b j))
      (word (F k).offsetCode ((F k).offset p.2.1 p.2.2.1 (r.b j))) tweak := by
  have hb : slice (word (rows (F k) zmod2Code) r.b) ((F k).rowEnum j).val 1 =
      word zmod2Code (r.b j) := by
    simpa only [tapeRow,show zmod2Code.width = 1 from rfl,Nat.mul_one] using
      tapeRow_exact zmod2Code r.b j
  simp only [packedLabel,tapeRow_exact,hb,branch_word]
  have hcast (b : ZMod 2) :
      selectPair (F k).offsetCode.width
        (word (F k).offsetCode p.2.1 ++ word (F k).offsetCode p.2.2.1) (decide (b = 1)) =
      word (F k).offsetCode ((F k).offset p.2.1 p.2.2.1 b) := by
    fin_cases b
    · simp only [Params.offset,selectPair]
      change HonestQPTFrame.slice _ 0 _ = word _ p.2.1
      simpa only [word_length,List.nil_append,List.length_nil] using
        HonestQPTFrame.slice_append [] (word (F k).offsetCode p.2.1)
        (word (F k).offsetCode p.2.2.1)
    · simp only [Params.offset,selectPair]
      change HonestQPTFrame.slice _ (F k).offsetCode.width _ = word _ p.2.2.1
      simpa only [word_length,List.append_nil] using
        HonestQPTFrame.slice_append (word (F k).offsetCode p.2.1) (word (F k).offsetCode p.2.2.1) []
  rw [hcast]

end QromOT.BatchOT.Global.CertifiedFixedCodec
