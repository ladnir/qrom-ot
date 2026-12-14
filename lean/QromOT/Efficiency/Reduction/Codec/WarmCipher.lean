import QromOT.Efficiency.Reduction.Codec.WarmArithmetic

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField HonestQPTPayload
open HonestQPTState (TapeFields)
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def warmCipherRow (A : Algebra F D) (k j : ℕ) (msg pad corr : Word) : Word :=
  let plain := chosenCipher (F k) (D k) msg
  let mask := chosenCipher (F k) (D k) pad
  let c := choiceBit corr j
  A.msgAdd.run (k,plain [false] j,mask c j) ++
    A.msgAdd.run (k,plain [true] j,mask (xor [true] c) j)

def warmCipherWord (A : Algebra F D) (k : ℕ) (msg pad corr : Word) : Word :=
  ((List.range (F k).n).map fun j => warmCipherRow A k j msg pad corr).flatten

theorem warmCipherRow_lift {X : Type} {i : X ↪ Word} {k j : X → ℕ} {msg pad corr : X → Word}
    (A : Algebra F D) (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hj : ComputableInPolyTime j i encUnary) (hm : ComputableInPolyTime msg i encBits)
    (hp : ComputableInPolyTime pad i encBits) (hc : ComputableInPolyTime corr i encBits) :
    ComputableInPolyTime (fun x => warmCipherRow A (k x) (j x) (msg x) (pad x) (corr x)) i encBits := by
  let bit := choiceBit_lift hc hj
  exact bitsAppend
    (A.msgAdd.lift hk (chosenCipher_lift w hk hj hm (const [false])) (chosenCipher_lift w hk hj hp bit))
    (A.msgAdd.lift hk (chosenCipher_lift w hk hj hm (const [true]))
      (chosenCipher_lift w hk hj hp (xor_lift (const [true]) bit)))

theorem warmCipherWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {msg pad corr : X → Word}
    (A : Algebra F D) (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hm : ComputableInPolyTime msg i encBits) (hp : ComputableInPolyTime pad i encBits)
    (hc : ComputableInPolyTime corr i encBits) :
    ComputableInPolyTime (fun x => warmCipherWord A (k x) (msg x) (pad x) (corr x)) i encBits := by
  let p := fst i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun x j => warmCipherRow A (k x) j (msg x) (pad x) (corr x))
    (warmCipherRow_lift A w (hk.comp p) (snd i encUnary) (hm.comp p) (hp.comp p) (hc.comp p)))

theorem warmCipherRow_exact (A : Algebra F D) (k : ℕ) (j : Fin (F k).n)
    (m p : (F k).Pairs) (c : (F k).Choice) :
    warmCipherRow A k j.val (word (pairs (F k) (D k)) m) (word (pairs (F k) (D k)) p)
      (word (choice (F k)) c) =
      word ((D k).message.pi 2) (fun b : ZMod 2 => m j b + p j (b + c j)) := by
  have zero : [false] = word zmod2Code 0 := rfl
  have one : [true] = word zmod2Code 1 := rfl
  simp only [warmCipherRow,choiceBit_exact,zero,one,xor_word,chosenCipher_exact,A.msgAdd.exact]
  erw [SimQPT.packed_vector (D k).message
    (show Fin 2 → (F k).M from fun b : ZMod 2 => m j b + p j (b + c j))]
  simp [List.finRange]
  change _ = word (D k).message (m j 0 + p j ((0 : ZMod 2) + c j)) ++ _
  rw [zero_add]
  rfl

theorem warmCipherWord_exact (A : Algebra F D) (k : ℕ)
    (m p : (F k).Pairs) (c : (F k).Choice) :
    warmCipherWord A k (word (pairs (F k) (D k)) m) (word (pairs (F k) (D k)) p)
      (word (choice (F k)) c) =
      word (pairs (F k) (D k)) (fun j b => m j b + p j (b + c j)) := by
  rw [warmCipherWord,List.map_range_eq_ofFn]
  change _ = word (((D k).message.pi 2).pi (F k).n) _
  erw [SimQPT.packed_vector ((D k).message.pi 2)
    (show Fin (F k).n → Fin 2 → (F k).M from fun j (b : ZMod 2) => m j b + p j (b + c j))]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  exact warmCipherRow_exact A k j m p c

end QromOT.BatchOT.Global.CertifiedFixedCodec
