import QromOT.Efficiency.Reduction.Codec.Correction

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField HonestQPTPayload
open HonestQPTState (TapeFields)
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def warmSelectWord (P : Params) (D : Fields P) (pairs choice : Word) : Word :=
  ((List.range P.n).map fun j => chosenCipher P D pairs (choiceBit choice j) j).flatten

def warmXorWord (P : Params) (a b : Word) : Word :=
  ((List.range P.n).map fun j => xor (choiceBit a j) (choiceBit b j)).flatten

theorem warmSelectWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {m c : X → Word}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hm : ComputableInPolyTime m i encBits) (hc : ComputableInPolyTime c i encBits) :
    ComputableInPolyTime (fun x => warmSelectWord (F (k x)) (D (k x)) (m x) (c x)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun x j => chosenCipher (F (k x)) (D (k x)) (m x) (choiceBit (c x) j) j)
    (chosenCipher_lift w (hk.comp p) j (hm.comp p) (choiceBit_lift (hc.comp p) j)))

theorem warmXorWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {a b : X → Word}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (ha : ComputableInPolyTime a i encBits) (hb : ComputableInPolyTime b i encBits) :
    ComputableInPolyTime (fun x => warmXorWord (F (k x)) (a x) (b x)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun x j => xor (choiceBit (a x) j) (choiceBit (b x) j))
    (xor_lift (choiceBit_lift (ha.comp p) j) (choiceBit_lift (hb.comp p) j)))

theorem warmSelectWord_exact {P : Params} (D : Fields P) (y : P.Pairs) (b : P.Choice) :
    warmSelectWord P D (word (pairs P D) y) (word (choice P) b) =
      word (output P D) (select y b) := by
  rw [warmSelectWord,List.map_range_eq_ofFn]
  change _ = word (D.message.pi P.n) (fun j => y j (b j))
  rw [SimQPT.packed_vector D.message (fun j => y j (b j))]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  rw [choiceBit_exact,chosenCipher_exact]
  rfl

theorem warmXorWord_exact {P : Params} (a b : P.Choice) :
    warmXorWord P (word (choice P) a) (word (choice P) b) =
      word (choice P) (fun j => a j + b j) := by
  rw [warmXorWord,List.map_range_eq_ofFn]
  change _ = word (zmod2Code.pi P.n) _
  rw [SimQPT.packed_vector zmod2Code (fun j => a j + b j)]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  rw [choiceBit_exact,choiceBit_exact,xor_word]
  rfl

end QromOT.BatchOT.Global.CertifiedFixedCodec
