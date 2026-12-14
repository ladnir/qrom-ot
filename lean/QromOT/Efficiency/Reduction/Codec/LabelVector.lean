import QromOT.Efficiency.Reduction.Codec.PackedLabels
import QromOT.Efficiency.Simulator.PackedVector

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def packedLabels (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (setup tweak keys cts branches offsets : Word) : Word :=
  ((List.range (Fintype.card (F k).Row)).map fun j =>
    packedLabel A B k j setup tweak keys cts branches offsets).flatten

theorem packedLabels_lift {X : Type} {i : X ↪ Word} {k : X → ℕ}
    {setup tweak keys cts branches offsets : X → Word}
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime setup i encBits) (ht : ComputableInPolyTime tweak i encBits)
    (hkey : ComputableInPolyTime keys i encBits) (hct : ComputableInPolyTime cts i encBits)
    (hb : ComputableInPolyTime branches i encBits) (ho : ComputableInPolyTime offsets i encBits) :
    ComputableInPolyTime (fun x => packedLabels A B (k x) (setup x) (tweak x)
      (keys x) (cts x) (branches x) (offsets x)) i encBits := by
  let p := fst i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun x j => packedLabel A B (k x) j (setup x) (tweak x) (keys x) (cts x) (branches x) (offsets x))
    (packedLabel_lift A B w (hk.comp p) (snd i encUnary) (hs.comp p) (ht.comp p)
      (hkey.comp p) (hct.comp p) (hb.comp p) (ho.comp p)))

theorem packedLabels_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (tab : (F k).Table) (r : RecvCoins (F k)) (ρ : (F k).Seed) (p : (F k).Packet) :
    packedLabels A B k (mainWord (F k) .setupShared tab.shared)
      (mainWord (F k) .tweakExp (tab ⟨.tweakExp,ρ⟩))
      (word (rows (F k) (T k).keygen) r.key) (word (rows (F k) (F k).rowCtCode) p.2.2.2)
      (word (rows (F k) zmod2Code) r.b)
      (word (F k).offsetCode p.2.1 ++ word (F k).offsetCode p.2.2.1) =
    word (rows (F k) (F k).labCode) (Receiver.labels tab r ρ p) := by
  rw [packedLabels,List.map_range_eq_ofFn]
  change _ = word ((F k).labCode.pi _) (fun j => Receiver.labels tab r ρ p ((F k).rowEnum.symm j))
  rw [SimQPT.packed_vector (F k).labCode]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  have h := packedLabel_exact A B k r p ((F k).rowEnum.symm j)
    (mainWord (F k) .setupShared tab.shared) (mainWord (F k) .tweakExp (tab ⟨.tweakExp,ρ⟩))
  rw [(F k).rowEnum.apply_symm_apply] at h
  exact h.trans (receiverDecodedRow_exact A B k tab r ρ p ((F k).rowEnum.symm j))

end QromOT.BatchOT.Global.CertifiedFixedCodec
