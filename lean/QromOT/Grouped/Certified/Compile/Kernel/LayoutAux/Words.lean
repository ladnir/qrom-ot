import QromOT.Regev.Encoding.Kernel

/-! # X1k3 helpers: reading and writing bit-vector words

The layout kernels compute every output bit from a constant number of input bits. This file
gives the word facts they need on the codes `bitsCode m` (one bit per coefficient, in order),
`c.pi N` (consecutive blocks) and `gridCode N m = (bitsCode m).pi N`:

* `getD_bits`, `getD_pi`, `getD_grid`: the bit at a position of a code word;
* `emit_eq_word`: a bitwise program `emit m f` outputs the word of `v` when `f` computes the
  bits of `v`;
* `grid_word`: a grid of bits has the word of its row-major flattening (`finProdFinEquiv`);
* `pi_pi_word`: a nested tuple has the word of its row-major flattening, for any element code.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.RegevField (emit emit_word)
open QromOT.BatchOT.FS.Growing (bitCode bitsCode gridCode)
open QromOT.BatchOT.FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)

/-! ### Lists -/

theorem flatten_getD {α : Type} (w : ℕ) (d : α) :
    ∀ (L : List (List α)), (∀ l ∈ L, l.length = w) → ∀ (i j : ℕ), j < w →
      L.flatten.getD (w * i + j) d = (L.getD i []).getD j d
  | [], _, i, j, _ => by simp
  | l :: L, hL, i, j, hj => by
    have hl : l.length = w := hL l (by simp)
    cases i with
    | zero =>
      simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    | succ i =>
      simp only [List.flatten_cons, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; nlinarith)]
      rw [hl, show w * (i + 1) + j - w = w * i + j by rw [Nat.mul_succ]; omega]
      exact flatten_getD w d L (fun l h => hL l (List.mem_cons_of_mem _ h)) i j hj

/-! ### Reading code words -/

theorem word_bits {m : ℕ} (v : Fin m → ZMod 2) :
    word (bitsCode m) v = List.ofFn (fun i => branchBit (v i)) :=
  QromOT.BatchOT.FS.Asym.Narrow.BinaryWords.code_bits v

theorem bits_width' (m : ℕ) : (bitsCode m).width = m := Nat.mul_one m

theorem getD_bits {m : ℕ} (v : Fin m → ZMod 2) (t : Fin m) :
    (word (bitsCode m) v).getD t false = branchBit (v t) := by
  rw [word_bits, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem getD_pi {X : Type} (c : BitCode X) {N : ℕ} (v : Fin N → X) (i : Fin N) (j : ℕ)
    (hj : j < c.width) :
    (word (c.pi N) v).getD (c.width * i + j) false = (word c (v i)).getD j false := by
  rw [Global.SimQPT.packed_vector, flatten_getD c.width false _ ?_ i j hj]
  · refine congrArg (fun l : List Bool => l.getD j false) ?_
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  · intro l hl
    simp only [List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨_, rfl⟩ := hl
    exact List.length_ofFn

theorem getD_grid {N m : ℕ} (y : Fin N → Fin m → ZMod 2) (i : Fin N) (c : Fin m) :
    (word (gridCode N m) y).getD (m * i + c) false = branchBit (y i c) := by
  have h := getD_pi (bitsCode m) y i c (by rw [bits_width']; exact c.isLt)
  rw [bits_width'] at h
  rw [show gridCode N m = (bitsCode m).pi N from rfl, h, getD_bits]

/-! ### Writing code words -/

theorem emit_eq_word (m : ℕ) (f : ℕ → Bool) (v : Fin m → ZMod 2)
    (h : ∀ t : Fin m, f t = branchBit (v t)) : emit m f = word (bitsCode m) v := by
  rw [emit_word]
  congr 1
  funext t
  rw [h t]
  simp

theorem word_ext {X Y : Type} (c : BitCode X) (d : BitCode Y) (x : X) (y : Y)
    (hw : c.width = d.width)
    (h : ∀ t, t < c.width → (word c x).getD t false = (word d y).getD t false) :
    word c x = word d y := by
  apply List.ext_getElem
  · rw [Global.CertifiedPartyUniform.length_word, Global.CertifiedPartyUniform.length_word, hw]
  · intro t h1 h2
    have h1' : t < c.width := by rwa [Global.CertifiedPartyUniform.length_word] at h1
    have := h t h1'
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- **A grid of bits has the word of its row-major flattening.** -/
theorem grid_word {N m : ℕ} (y : Fin N → Fin m → ZMod 2) :
    word (gridCode N m) y = word (bitsCode (N * m))
      (fun t => y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  apply word_ext _ _ _ _ (by simp [gridCode, bits_width'])
  intro t ht
  have ht' : t < N * m := by simpa [gridCode, bits_width'] using ht
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at ht')
  have hq : t / m < N := (Nat.div_lt_iff_lt_mul hm).2 ht'
  have e : t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
  have := getD_grid y ⟨t / m, hq⟩ ⟨t % m, Nat.mod_lt _ hm⟩
  simp only at this
  rw [← e] at this
  rw [this, getD_bits (m := N * m) _ ⟨t, ht'⟩]
  congr 2

/-- **A nested tuple has the word of its row-major flattening.** -/
theorem pi_pi_word {X : Type} (c : BitCode X) {N m : ℕ} (y : Fin N → Fin m → X) :
    word ((c.pi m).pi N) y = word (c.pi (N * m))
      (fun t => y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  simp only [Global.SimQPT.packed_vector, ← List.ofFn_eq_map]
  rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp]
  congr 1
  apply congrArg List.ofFn
  funext j
  have : (finProdFinEquiv.symm ⟨i * m + j, by
      have := Nat.mul_le_mul_right m i.isLt; rw [Nat.succ_mul] at this; omega⟩ : Fin N × Fin m) =
      (i, j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [this]

/-- A tuple over `Fin m'` has the word of its reindexing along `m = m'`. -/
theorem pi_cast_word {X : Type} (c : BitCode X) {m m' : ℕ} (h : m = m') (x : Fin m' → X) :
    word (c.pi m') x = word (c.pi m) (x ∘ Fin.cast h) := by
  subst h
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel
