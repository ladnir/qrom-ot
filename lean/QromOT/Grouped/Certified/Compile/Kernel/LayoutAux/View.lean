import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.Words
import QromOT.Grouped.Certified.Codes.AddressInput
import QromOT.Grouped.Certified.Codes.WireFields

/-! # X1k3: the four-way layout view as a word program

For `shape k` the layout is `fourLayout (padEquiv k)`: a branch `a : Digit` views the pad data
`(x, y) : Pad U × Pad U` (`U = Fin (n k)`) as the two pads `(e⁻¹ (x + line a y), e⁻¹ y)` and the
inverse view sends `(l, w)` to `(e l + line a (e w), e w)`.

Words. A branch has the word of `digitCode` (two bits, `a 0` first), pad data the word of
`dataCode k` (two `gridCode (n k) 2` blocks, row-major), and a pair of pads the word of
`padsCode k` (two `bitsCode (n k * 2)` blocks). The pad equivalence `padEquiv k` does not move
any bit (`pad_word`), so the view and its inverse are the same bit program `viewWord`: bit `t`
of the first block is `x_t ⊕ (a · y_{⌊t/2⌋})_{t mod 2}` (`lineBit`), the second block is copied.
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
open QromOT.BatchOT.Global.RegevField (emit emit_ppt)
open QromOT.BatchOT.Global.HonestQPTField (encTwo)
open QromOT.BatchOT.FS.Growing
open QromOT.BatchOT.FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open QromOT.BatchOT.FS.Asym.Narrow.BinaryWords (branch_add)

/-! ### Codes -/

/-- Pad data `Pad U × Pad U`: two row-major grids of digits (the `D` part of `Wire.packet`). -/
abbrev dataCode (k : ℕ) : BitCode (shape k).D := (gridCode (n k) 2).prod (gridCode (n k) 2)

/-- A pair of pads, each in `n k * 2` bits (`(batch k).padCode`). -/
abbrev padsCode (k : ℕ) : BitCode ((batch k).Pad × (batch k).Pad) :=
  (bitsCode (n k * 2)).prod (bitsCode (n k * 2))

theorem packet_eq (k : ℕ) : Wire.packet k = (bitsCode (keySize k)).prod (dataCode k) := rfl

theorem pad_width (k : ℕ) : (bitsCode (n k * 2)).width = n k * 2 := bits_width' _

theorem grid_width (N : ℕ) : (gridCode N 2).width = N * 2 := by
  change N * (2 * 1) = N * 2
  rfl

/-- **The pad equivalence does not move any bit.** -/
theorem pad_word (k : ℕ) (y : Layout.Pad (Fin (n k))) :
    word (bitsCode (n k * 2)) ((padEquiv k).symm y) = word (gridCode (n k) 2) y :=
  (grid_word y).symm

theorem pad_word' (k : ℕ) (v : (batch k).Pad) :
    word (bitsCode (n k * 2)) v = word (gridCode (n k) 2) (padEquiv k v) := by
  rw [← pad_word, AddEquiv.symm_apply_apply]

/-! ### The bit program -/

/-- Coordinate `c` of the product `a · y` modulo `X² + X + 1`, on bits. -/
def mulBit (a0 a1 y0 y1 c : Bool) : Bool :=
  if c then (a0 && y1) ^^ (a1 && y0) ^^ (a1 && y1) else (a0 && y0) ^^ (a1 && y1)

theorem mulBit_eq : ∀ (a y : Layout.Digit) (c : Fin 2),
    mulBit (branchBit (a 0)) (branchBit (a 1)) (branchBit (y 0)) (branchBit (y 1))
      (c.val % 2 == 1) = branchBit (Layout.mul a y c) := by
  decide

/-- Bit `t` of `x + line a y`, where `pw` holds `x` and, from position `m`, `y`. -/
def lineBit (aw pw : List Bool) (m t : ℕ) : Bool :=
  Bool.xor (pw.getD t false) (mulBit (aw.getD 0 false) (aw.getD 1 false)
    (pw.getD (m + (t - t % 2)) false) (pw.getD (m + (t - t % 2) + 1) false) (t % 2 == 1))

/-- **The layout view and its inverse** on words: input `(k, branch word, data word)`. -/
def viewWord (x : ℕ × List Bool × List Bool) : List Bool :=
  emit (n x.1 * 2) (fun t => lineBit x.2.1 x.2.2 (n x.1 * 2) t) ++ x.2.2.drop (n x.1 * 2)

theorem mulBit_ppt : ComputableInPolyTime
    (fun p : Bool × Bool × Bool × Bool × Bool => mulBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool)))) encBool :=
  of_finite _

theorem lineBit_ppt {α : Type} {input : α ↪ List Bool} {aw pw : α → List Bool} {m t : α → ℕ}
    (ha : ComputableInPolyTime aw input encBits) (hp : ComputableInPolyTime pw input encBits)
    (hm : ComputableInPolyTime m input encUnary) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun x => lineBit (aw x) (pw x) (m x) (t x)) input encBool := by
  have hb : ComputableInPolyTime (fun x => t x - t x % 2) input encUnary :=
    unary_sub' ht (unary_mod' ht (const 2))
  have hi := unary_add' hm hb
  have hc : ComputableInPolyTime (fun x => t x % 2 == 1) input encBool :=
    unary_beq (unary_mod' ht (const 2)) (const 1)
  have hmul := mulBit_ppt.comp ((bitsGetDWithInput ha (const 0) false).prod
    ((bitsGetDWithInput ha (const 1) false).prod ((bitsGetDWithInput hp hi false).prod
      ((bitsGetDWithInput hp (unary_add' hi (const 1)) false).prod hc))))
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => Bool.xor p.1 p.2)
      (encProd encBool encBool) encBool := of_finite _
  exact hxor.comp ((bitsGetDWithInput hp ht false).prod hmul)

theorem viewWord_ppt : ComputableInPolyTime viewWord (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  have hm : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => n x.1 * 2)
      (encProd encUnary encTwo) encUnary := unary_mul' (n_ppt.comp hk) (const 2)
  have hp := ComputableInPolyTime.fst (encProd encUnary encTwo) encUnary
  have ht := ComputableInPolyTime.snd (encProd encUnary encTwo) encUnary
  have hy := hx.comp hp
  exact bitsAppend (emit_ppt hm (lineBit_ppt hy.fst' hy.snd' (hm.comp hp) ht))
    (bitsDropWithInput hx.snd' hm)

/-! ### Exactness -/

theorem digit_getD (a : Layout.Digit) (j : Fin 2) :
    (word digitCode a).getD j false = branchBit (a j) :=
  getD_bits a j

/-- **The bit program computes `x + line a y`** on the words of two grids. -/
theorem line_word (N : ℕ) (a : Layout.Digit) (y₁ y₂ : Layout.Pad (Fin N)) :
    emit (N * 2) (fun t => lineBit (word digitCode a)
      (word (gridCode N 2) y₁ ++ word (gridCode N 2) y₂) (N * 2) t) =
      word (gridCode N 2) (y₁ + Layout.line a y₂) := by
  rw [grid_word (y₁ + Layout.line a y₂)]
  apply emit_eq_word
  intro t
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [Equiv.symm_apply_apply]
  have hv : ((finProdFinEquiv (i, c) : Fin (N * 2)) : ℕ) = 2 * i + c := by
    rw [finProdFinEquiv_apply_val]; dsimp only; omega
  rw [hv]
  have hl : (word (gridCode N 2) y₁).length = N * 2 := by rw [length_word, grid_width]
  have hi := i.isLt
  have hc := c.isLt
  have h1 : (word (gridCode N 2) y₁ ++ word (gridCode N 2) y₂).getD (2 * i + c) false =
      branchBit (y₁ i c) := by
    rw [List.getD_append _ _ _ _ (by rw [hl]; omega), getD_grid]
  have hr (j : Fin 2) : (word (gridCode N 2) y₁ ++ word (gridCode N 2) y₂).getD
      (N * 2 + (2 * i + j)) false = branchBit (y₂ i j) := by
    rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left,
      getD_grid]
  have hm : 2 * (i : ℕ) + c - (2 * i + c) % 2 = 2 * i + (0 : Fin 2) := by
    simp only [Fin.val_zero]; omega
  have hm' : N * 2 + (2 * (i : ℕ) + (0 : Fin 2)) + 1 = N * 2 + (2 * i + (1 : Fin 2)) := by
    simp only [Fin.val_zero, Fin.val_one]; omega
  have hcm : (2 * (i : ℕ) + c) % 2 = c.val % 2 := by omega
  unfold lineBit
  have ha₀ : (word digitCode a).getD 0 false = branchBit (a 0) := digit_getD a 0
  have ha₁ : (word digitCode a).getD 1 false = branchBit (a 1) := digit_getD a 1
  rw [h1, hm, hm', hr, hr, hcm, ha₀, ha₁, mulBit_eq]
  exact (branch_add _ _).symm

/-- The view of `shape k` on typed pad data. -/
theorem view_apply (k : ℕ) (a : Layout.Digit) (y₁ y₂ : Layout.Pad (Fin (n k))) :
    (shape k).layout.view a (y₁, y₂) =
      ((padEquiv k).symm (y₁ + Layout.line a y₂), (padEquiv k).symm y₂) := rfl

/-- The inverse view of `shape k` on typed pads. -/
theorem view_symm_apply (k : ℕ) (a : Layout.Digit) (l w : (batch k).Pad) :
    ((shape k).layout.view a).symm (l, w) =
      (padEquiv k l + Layout.line a (padEquiv k w), padEquiv k w) := rfl

theorem viewWord_split (k : ℕ) (a : Layout.Digit) (y₁ y₂ : Layout.Pad (Fin (n k))) :
    viewWord (k, word digitCode a, word (gridCode (n k) 2) y₁ ++ word (gridCode (n k) 2) y₂) =
      word (gridCode (n k) 2) (y₁ + Layout.line a y₂) ++ word (gridCode (n k) 2) y₂ := by
  unfold viewWord
  dsimp only
  rw [line_word, List.drop_left' (by rw [length_word, grid_width])]

/-- **Exactness of the view.** -/
theorem viewWord_exact (k : ℕ) (a : Layout.Digit) (d : (shape k).D) :
    viewWord (k, word digitCode a, word (dataCode k) d) =
      word (padsCode k) ((shape k).layout.view a d) := by
  obtain ⟨y₁, y₂⟩ := d
  have e₁ : word (dataCode k) (y₁, y₂) =
      word (gridCode (n k) 2) y₁ ++ word (gridCode (n k) 2) y₂ := word_prod _ _ _
  have e₂ : word (padsCode k) ((shape k).layout.view a (y₁, y₂)) =
      word (bitsCode (n k * 2)) ((padEquiv k).symm (y₁ + Layout.line a y₂)) ++
        word (bitsCode (n k * 2)) ((padEquiv k).symm y₂) := word_prod _ _ _
  rw [e₁, e₂, pad_word, pad_word]
  exact viewWord_split k a y₁ y₂

/-- **Exactness of the inverse view** (the same program). -/
theorem viewWord_symm_exact (k : ℕ) (a : Layout.Digit) (p : (batch k).Pad × (batch k).Pad) :
    viewWord (k, word digitCode a, word (padsCode k) p) =
      word (dataCode k) (((shape k).layout.view a).symm p) := by
  obtain ⟨l, w⟩ := p
  have e₁ : word (padsCode k) (l, w) =
      word (bitsCode (n k * 2)) l ++ word (bitsCode (n k * 2)) w := word_prod _ _ _
  have e₂ : word (dataCode k) (((shape k).layout.view a).symm (l, w)) =
      word (gridCode (n k) 2) (padEquiv k l + Layout.line a (padEquiv k w)) ++
        word (gridCode (n k) 2) (padEquiv k w) := word_prod _ _ _
  rw [e₁, e₂, pad_word', pad_word' k w]
  exact viewWord_split k a _ _

end QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel
