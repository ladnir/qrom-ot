import QromOT.Efficiency.Reduction.Codec.Payload
import QromOT.Efficiency.Simulator.PackedVector

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTField HonestQPTPayload
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def correctionWord (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (seed selected lab : Word) : Word :=
  ((List.range (F k).n).map fun j => correctionBit A k (choiceBit selected j) (outAgg A B k j seed lab)).flatten

theorem correctionWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {seed selected lab : X → Word}
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime seed i encBits)
    (hc : ComputableInPolyTime selected i encBits) (hl : ComputableInPolyTime lab i encBits) :
    ComputableInPolyTime (fun x => correctionWord A B (k x) (seed x) (selected x) (lab x)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun x j => correctionBit A (k x) (choiceBit (selected x) j) (outAgg A B (k x) j (seed x) (lab x)))
    (correctionBit_lift A (hk.comp p) (choiceBit_lift (hc.comp p) j)
      (outAgg_lift A B w (hk.comp p) j (hs.comp p) (hl.comp p))))

theorem correctionWord_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (r : RecvCoins (F k)) (σ : (F k).Choice) (lab : (F k).Row → (F k).L) :
    correctionWord A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) lab) =
      word (choice (F k)) (fun j => σ j + (F k).π (mix ((F k).outRow r.ab j) lab)) := by
  rw [correctionWord,List.map_range_eq_ofFn]
  change _ = word (zmod2Code.pi (F k).n) _
  rw [SimQPT.packed_vector zmod2Code (fun j => σ j + (F k).π (mix ((F k).outRow r.ab j) lab))]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  rw [choiceBit_exact,outAgg_exact,correctionBit_exact]
  rfl

end QromOT.BatchOT.Global.CertifiedFixedCodec
