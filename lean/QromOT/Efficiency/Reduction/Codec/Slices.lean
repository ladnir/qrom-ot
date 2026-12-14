import QromOT.Efficiency.Reduction.Codec.Uniform
import QromOT.Efficiency.Simulator.PackedVector
import QromOT.Efficiency.Honest.Frame

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CertifiedNetworkPorts HonestQPTFrame Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false

theorem word_length {X : Type} (c : BitCode X) (x : X) : (word c x).length = c.width :=
  List.length_ofFn

/-- Recover a row directly from a fixed-width packed vector. -/
theorem slice_vector {X : Type} {n : ℕ} (c : BitCode X) (v : Fin n → X) (i : Fin n) :
    slice (word (c.pi n) v) (i.val * c.width) c.width = word c (v i) := by
  have hb : i.val * c.width + c.width ≤ n * c.width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  apply List.ext_getElem
  · simp only [slice, List.length_take, List.length_drop, word_length, BitCode.pi_width]
    omega
  · intro j h₁ h₂
    simp only [slice, List.getElem_take, List.getElem_drop, word, Function.Embedding.coeFn_mk, List.getElem_ofFn]
    have h := congrFun (congrFun (BitCode.block_unblock (fun i => c.enc (v i))) i)
      ⟨j, by simpa only [word_length] using h₂⟩
    have hi : (finProdFinEquiv (i, (⟨j, by simpa only [word_length] using h₂⟩ : Fin c.width))).val =
        i.val * c.width + j := by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
    have he : finProdFinEquiv (i, (⟨j, by simpa only [word_length] using h₂⟩ : Fin c.width)) =
        (⟨i.val * c.width + j, by omega⟩ : Fin (n * c.width)) := Fin.ext hi
    simpa only [BitCode.block, he, BitCode.pi_enc] using h

/-- A binary branch chooses one contiguous word. The selected word is copied
directly from the original pair with its canonical one-bit tag. -/
def selectPair (width : ℕ) (x : List Bool) (branch : Bool) : List Bool :=
  slice x (if branch then width else 0) width

theorem selectPair_word {X : Type} (c : BitCode X) (v : Fin 2 → X) (i : Fin 2) :
    selectPair c.width (word (c.pi 2) v) (i = 1) = word c (v i) := by
  fin_cases i
  · simpa [selectPair] using slice_vector c v (0 : Fin 2)
  · simpa [selectPair] using slice_vector c v (1 : Fin 2)

end QromOT.BatchOT.Global.CertifiedFixedCodec
