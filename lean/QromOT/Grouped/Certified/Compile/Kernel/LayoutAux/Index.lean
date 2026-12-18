import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.View
import QromOT.Regev.Encoding.Crypto

/-! # X1k3: blocks, branches, tails, bits and coordinates of `shape k` on words

* `blockWord w i x`: block `i` of width `w`; `block_pi` reads coordinate `i` of a tuple word.
* `branchIndex`: the position `a 0 + 2 a 1` of a branch among the four, read from its
  `digitCode` word; `branches_block`, `digitFun_block` select the block of a branch in the W2b
  codes `Wire.branches c` and `digitFun c`.
* `S.tail a = (a 0, a 1)` and `S.bits a = a` do not move any bit (`tail_word`,
  `tail_symm_word`, `bits_getD`); `scaleWord` computes `fun j => S.bits a j • δ`.
* `S.coord (i, j) = 2 i + j` (`coord_val`); regrouping by `S.coord` does not move any bit
  (`coord_word`, `coord_symm_word`); `rowsWord` reads `fun j => base (S.coord (i, j))`.
* `xorWord`: the sum of two grids of bits (`xorWord_grid`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open QromOT.BatchOT.Global.RegevField (emit emit_ppt indexValue indexValue_ppt indexValue_fin)
open QromOT.BatchOT.Global.HonestQPTField (encTwo)
open QromOT.BatchOT.FS.Growing
open QromOT.BatchOT.FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open QromOT.BatchOT.FS.Asym.Narrow.BinaryWords (branch_add)

/-! ### Blocks -/

/-- Block `i` of width `w` of a word. -/
def blockWord (w i : ℕ) (x : List Bool) : List Bool := (x.drop (w * i)).take w

theorem blockWord_ppt {α : Type} {input : α ↪ List Bool} {w i : α → ℕ} {x : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => blockWord (w a) (i a) (x a)) input encBits :=
  bitsTakeWithInput (bitsDropWithInput hx (unary_mul' hw hi)) hw

/-- **Block `i` of a tuple word is the word of coordinate `i`.** -/
theorem block_pi {X : Type} (c : BitCode X) {N : ℕ} (v : Fin N → X) (i : Fin N) :
    blockWord c.width i (word (c.pi N) v) = word c (v i) := by
  have hlen : (word (c.pi N) v).length = N * c.width := by rw [length_word, BitCode.pi_width]
  have hi : c.width * i + c.width ≤ N * c.width := by
    calc c.width * i + c.width = c.width * (i + 1) := by ring
      _ ≤ c.width * N := Nat.mul_le_mul_left _ i.isLt
      _ = N * c.width := Nat.mul_comm _ _
  apply List.ext_getElem
  · rw [blockWord, List.length_take, List.length_drop, hlen, length_word]; omega
  · intro t h1 h2
    have ht : t < c.width := by rwa [length_word] at h2
    have h := getD_pi c v i t ht
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ h2] at h
    simp only [blockWord, List.getElem_take, List.getElem_drop]
    exact h

/-! ### Branches -/

/-- The position of a branch among the four, `a 0 + 2 a 1`, read from its two bits. -/
def branchIndex (aw : List Bool) : ℕ :=
  (if aw.getD 0 false then 1 else 0) + 2 * (if aw.getD 1 false then 1 else 0)

theorem branchIndex_ppt {α : Type} {input : α ↪ List Bool} {aw : α → List Bool}
    (ha : ComputableInPolyTime aw input encBits) :
    ComputableInPolyTime (fun x => branchIndex (aw x)) input encUnary := by
  have hf : ComputableInPolyTime
      (fun p : Bool × Bool => (if p.1 then 1 else 0) + 2 * (if p.2 then 1 else 0))
      (encProd encBool encBool) encUnary := of_finite _
  exact hf.comp ((bitsGetDWithInput ha (const 0) false).prod (bitsGetDWithInput ha (const 1) false))

theorem branchIndex_digit (a : Layout.Digit) :
    branchIndex (word digitCode a) = (Wire.branchEquiv a : ℕ) := by
  have h₀ : (word digitCode a).getD 0 false = branchBit (a 0) := digit_getD a 0
  have h₁ : (word digitCode a).getD 1 false = branchBit (a 1) := digit_getD a 1
  unfold branchIndex
  rw [h₀, h₁]
  revert a
  decide

/-- **The block of a branch** in a `Wire.branches` word. -/
theorem branches_block {X : Type} (c : BitCode X) (f : Layout.Digit → X) (a : Layout.Digit) :
    blockWord c.width (branchIndex (word digitCode a)) (word (Wire.branches c) f) = word c (f a) := by
  rw [branchIndex_digit]
  change blockWord c.width (Wire.branchEquiv a)
    (word (c.pi (2 ^ 2)) (Equiv.arrowCongr Wire.branchEquiv (Equiv.refl X) f)) = _
  rw [block_pi]
  simp

/-- **The block of a branch** in a `digitFun` word. -/
theorem digitFun_block {X : Type} (c : BitCode X) (f : Layout.Digit → X) (a : Layout.Digit) :
    blockWord c.width (branchIndex (word digitCode a)) (word (digitFun c) f) = word c (f a) := by
  have h : branchIndex (word digitCode a) = (digitEquiv a : ℕ) := branchIndex_digit a
  rw [h]
  change blockWord c.width (digitEquiv a)
    (word (c.pi 4) (Equiv.arrowCongr digitEquiv (Equiv.refl X) f)) = _
  rw [block_pi]
  simp

/-! ### Tails and bits -/

/-- A tail `(h, b) : H × ZMod 2` of `shape k` in two bits. -/
abbrev tailCode : BitCode (ZMod 2 × ZMod 2) := bitCode.prod bitCode

theorem tail_apply (k : ℕ) (a : Layout.Digit) : (shape k).tail a = (a 0, a 1) := rfl

theorem bit_word (x : ZMod 2) : word bitCode x = [branchBit x] := by
  revert x
  decide

theorem digit_word (a : Layout.Digit) : word digitCode a = [branchBit (a 0), branchBit (a 1)] := by
  rw [show digitCode = bitsCode 2 from rfl, word_bits]
  simp [List.ofFn_succ]

/-- **The tail of a branch does not move any bit.** -/
theorem tail_word (k : ℕ) (a : Layout.Digit) :
    word tailCode ((shape k).tail a) = word digitCode a := by
  rw [tail_apply, word_prod, bit_word, bit_word, digit_word]
  rfl

theorem tail_symm_word (k : ℕ) (p : ZMod 2 × ZMod 2) :
    word digitCode ((shape k).tail.symm p) = word tailCode p := by
  rw [← tail_word k, Equiv.apply_symm_apply]

theorem bits_apply (k : ℕ) (a : Layout.Digit) : (shape k).bits a = a := rfl

/-- Bit `j` of a branch word is `S.bits a j`. -/
theorem bits_getD (k : ℕ) (a : Layout.Digit) (j : Fin 2) :
    (word digitCode a).getD j false = branchBit ((shape k).bits a j) :=
  digit_getD a j

theorem branch_mul (x y : ZMod 2) : branchBit (x * y) = (branchBit x && branchBit y) := by
  fin_cases x <;> fin_cases y <;> decide

theorem pi_two_word {X : Type} (c : BitCode X) (y : Fin 2 → X) :
    word (c.pi 2) y = word c (y 0) ++ word c (y 1) := by
  rw [Global.SimQPT.packed_vector]
  simp [List.finRange_succ]

/-- `fun j => S.bits a j • δ` on words: input `(k, branch word, label word)`. -/
def scaleWord (x : ℕ × List Bool × List Bool) : List Bool :=
  emit (label x.1) (fun t => x.2.1.getD 0 false && x.2.2.getD t false) ++
    emit (label x.1) (fun t => x.2.1.getD 1 false && x.2.2.getD t false)

theorem scaleWord_ppt : ComputableInPolyTime scaleWord (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  have hL : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => label x.1)
      (encProd encUnary encTwo) encUnary := label_ppt.comp hk
  have hp := ComputableInPolyTime.fst (encProd encUnary encTwo) encUnary
  have ht := ComputableInPolyTime.snd (encProd encUnary encTwo) encUnary
  have hy := hx.comp hp
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encProd encBool encBool) encBool := of_finite _
  exact bitsAppend
    (emit_ppt hL (hand.comp ((bitsGetDWithInput hy.fst' (const 0) false).prod
      (bitsGetDWithInput hy.snd' ht false))))
    (emit_ppt hL (hand.comp ((bitsGetDWithInput hy.fst' (const 1) false).prod
      (bitsGetDWithInput hy.snd' ht false))))

/-- **Exactness of `scaleWord`.** -/
theorem scaleWord_exact (k : ℕ) (a : Layout.Digit) (δ : (batch k).L) :
    scaleWord (k, word digitCode a, word (batch k).labCode δ) =
      word ((batch k).labCode.pi 2) (fun j => (shape k).bits a j • δ) := by
  rw [pi_two_word]
  unfold scaleWord
  dsimp only
  have h₀ : (word digitCode a).getD 0 false = branchBit (a 0) := digit_getD a 0
  have h₁ : (word digitCode a).getD 1 false = branchBit (a 1) := digit_getD a 1
  rw [h₀, h₁]
  have hδ (t : Fin (label k)) : (word (batch k).labCode δ).getD t false = branchBit (δ t) :=
    getD_bits δ t
  congr 1
  · apply emit_eq_word
    intro t
    rw [hδ]
    change _ = branchBit (a 0 * δ t)
    rw [branch_mul]
  · apply emit_eq_word
    intro t
    rw [hδ]
    change _ = branchBit (a 1 * δ t)
    rw [branch_mul]

/-! ### Coordinates -/

theorem coord_val (k : ℕ) (i : Fin (n k)) (j : Fin 2) :
    Fin.val (n := rawRows k) ((shape k).coord (i, j)) = 2 * (i : ℕ) + (j : ℕ) := by
  change ((finProdFinEquiv (i, j) : Fin (n k * 2)) : ℕ) = _
  rw [finProdFinEquiv_apply_val]
  dsimp only
  omega

theorem coord_symm_fst (k : ℕ) (p : (batch k).Row) :
    Fin.val (n := n k) ((shape k).coord.symm p).1 = Fin.val (n := rawRows k) p / 2 := by
  change ((finProdFinEquiv.symm (Fin.cast (Nat.mul_two (n k)).symm p)).1 : ℕ) = _
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem coord_symm_snd (k : ℕ) (p : (batch k).Row) :
    Fin.val (n := 2) ((shape k).coord.symm p).2 = Fin.val (n := rawRows k) p % 2 := by
  change ((finProdFinEquiv.symm (Fin.cast (Nat.mul_two (n k)).symm p)).2 : ℕ) = _
  simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]

/-- **Regrouping rows by `S.coord` does not move any bit.** -/
theorem coord_word {X : Type} (c : BitCode X) (k : ℕ) (f : (batch k).Row → X) :
    word ((c.pi 2).pi (n k)) (fun i j => f ((shape k).coord (i, j))) =
      word (c.pi (rawRows k)) f := by
  have h : n k * 2 = rawRows k := Nat.mul_two (n k)
  rw [pi_pi_word, pi_cast_word c h f]
  congr 1
  funext t
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  change ((finProdFinEquiv (finProdFinEquiv.symm t) : Fin (n k * 2)) : ℕ) = t
  rw [Equiv.apply_symm_apply]

theorem coord_symm_word {X : Type} (c : BitCode X) (k : ℕ) (y : Fin (n k) → Fin 2 → X) :
    word (c.pi (rawRows k)) (fun p => y ((shape k).coord.symm p).1 ((shape k).coord.symm p).2) =
      word ((c.pi 2).pi (n k)) y := by
  rw [← coord_word]
  congr 1
  funext i j
  simp

/-- The labels of the rows of group `i`: input `(k, rows word, group word)`. -/
def rowsWord (x : ℕ × List Bool × List Bool) : List Bool :=
  blockWord (2 * label x.1) (indexValue (n x.1) x.2.2) x.2.1

theorem rowsWord_ppt : ComputableInPolyTime rowsWord (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  exact blockWord_ppt (unary_mul' (const 2) (label_ppt.comp hk))
    (indexValue_ppt (n_ppt.comp hk) hx.snd') hx.fst'

/-- **Exactness of `rowsWord`.** -/
theorem rowsWord_exact (k : ℕ) (base : (batch k).Row → (batch k).L) (i : Fin (n k)) :
    rowsWord (k, word ((batch k).labCode.pi (rawRows k)) base, word (groupCode k) i) =
      word ((batch k).labCode.pi 2) (fun j => base ((shape k).coord (i, j))) := by
  have hb := block_pi ((batch k).labCode.pi 2) (fun i j => base ((shape k).coord (i, j))) i
  rw [coord_word] at hb
  have hw : ((batch k).labCode.pi 2).width = 2 * label k := by
    change 2 * (bitsCode (label k)).width = _
    rw [bits_width']
  rw [hw] at hb
  unfold rowsWord
  dsimp only
  rw [show indexValue (n k) (word (groupCode k) i) = i from indexValue_fin _ _ _ i]
  exact hb

/-! ### Sums of grids -/

/-- Bitwise sum of the first `m` bits of two words. -/
def xorWord (m : ℕ) (u v : List Bool) : List Bool :=
  emit m (fun t => Bool.xor (u.getD t false) (v.getD t false))

theorem xorWord_ppt {α : Type} {input : α ↪ List Bool} {m : α → ℕ} {u v : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary) (hu : ComputableInPolyTime u input encBits)
    (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun x => xorWord (m x) (u x) (v x)) input encBits := by
  have hp := ComputableInPolyTime.fst input encUnary
  have ht := ComputableInPolyTime.snd input encUnary
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => Bool.xor p.1 p.2)
      (encProd encBool encBool) encBool := of_finite _
  exact emit_ppt hm (hxor.comp ((bitsGetDWithInput (hu.comp hp) ht false).prod
    (bitsGetDWithInput (hv.comp hp) ht false)))

/-- **The sum of two grids of bits.** -/
theorem xorWord_grid {N m : ℕ} (x y : Fin N → Fin m → ZMod 2) :
    xorWord (N * m) (word (gridCode N m) x) (word (gridCode N m) y) =
      word (gridCode N m) (x + y) := by
  rw [grid_word x, grid_word y, grid_word (x + y)]
  apply emit_eq_word
  intro t
  rw [getD_bits, getD_bits]
  simp only [Pi.add_apply, branch_add]

end QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel
