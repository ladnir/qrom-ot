import QromOT.Grouped.Certified.Compile.Gather
import QromOT.Grouped.Certified.Compile.Kernel.Layout
import QromOT.Efficiency.Honest.Index

/-! # X1p2a helpers: decoding, the dependent bind, index words and block reads

* `fullDec c h w`: an arbitrary word read as a value of the full code `c` (first `c.width` bits,
  zeros past the end). On a code word it is the inverse of `word c` (`fullDec_word`), and its
  word is the normalized prefix `normWord c.width w` (`word_fullDec`, `normWord_ppt`).
* `Compiled.bindD`: `Compiled.bind` whose continuation is compiled over the index extended by
  the raw word of the first result, read back with `fullDec`.
* `clampFin`, `digitAt`: total index families over `ℕ` for `Compiled.gather`, with their words
  (`groupAt_ppt`, `digitAt_ppt`).
* `blockWord` reads of tuple codes transported along an enumeration (`block_transfer`), and
  the loop form `pi_flatMap` of a tuple word.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay
open QromOT.BatchOT.Global.RegevField (emit emit_ppt)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → bitIndex
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_exact index_lift indexWidth)

namespace BodyAux

/-! ### Full codes: reading arbitrary words -/

/-- An arbitrary word read with a full code: its first `width` bits, zeros past the end. -/
def fullDec {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (w : List Bool) : X :=
  Function.surjInv h (fun t => w.getD t false)

theorem word_eq_ofFn {X : Type} (c : BitCode X) (x : X) : word c x = List.ofFn (c.enc x) := rfl

theorem fullDec_word {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (x : X) :
    fullDec c h (word c x) = x := by
  apply c.enc.injective
  rw [fullDec, Function.surjInv_eq h]
  funext t
  rw [word_eq_ofFn, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The first `m` bits of a word, padded with zeros. -/
def normWord (m : ℕ) (w : List Bool) : List Bool := emit m (fun t => w.getD t false)

theorem word_fullDec {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (w : List Bool) :
    word c (fullDec c h w) = normWord c.width w := by
  rw [word_eq_ofFn, fullDec, Function.surjInv_eq h, normWord, emit, List.map_range_eq_ofFn]

theorem normWord_ppt {I : Type} {e : I ↪ List Bool} {m : I → ℕ} {w : I → List Bool}
    (hm : ComputableInPolyTime m e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => normWord (m x) (w x)) e encBits :=
  emit_ppt (f := fun p : I × ℕ => (w p.1).getD p.2 false) hm
    (bitsGetDWithInput (hw.comp (ComputableInPolyTime.fst e encUnary))
      (ComputableInPolyTime.snd e encUnary) false)

/-- **The word of a decoded value is polynomial time** in the index and the raw word. -/
theorem fullDec_ppt {β : Type} {e : β ↪ List Bool} {Y : β → Type} (cy : (b : β) → BitCode (Y b))
    (hfull : ∀ b, Function.Surjective (cy b).enc)
    (hw : ComputableInPolyTime (fun b => (cy b).width) e encUnary) :
    ComputableInPolyTime (fun c : β × List Bool => word (cy c.1) (fullDec (cy c.1) (hfull c.1) c.2))
      (encProd e encBits) encBits := by
  refine (normWord_ppt (hw.comp (ComputableInPolyTime.fst e encBits))
    (ComputableInPolyTime.snd e encBits)).of_enc_eq fun c => ?_
  rw [word_fullDec]
  rfl

/-! ### The dependent bind -/

variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- The fetcher over the index extended by a raw word. -/
abbrev Fetcher.ext (F : Fetcher Op e κ) : Fetcher Op (encProd e encBits) (fun c : β × List Bool => κ c.1) :=
  F.comap (encProd e encBits) Prod.fst (ComputableInPolyTime.fst e encBits)

/-- **Sequencing with a typed continuation**: the continuation is compiled over the index
extended by the raw word of the first result, which it reads with the full code `cy`. -/
def Compiled.bindD (F : Fetcher Op e κ) {Y Z : β → Type} {cy : (b : β) → BitCode (Y b)}
    {cz : (b : β) → BitCode (Z b)} {p : (b : β) → (shape (κ b)).Code (Y b)}
    (hp : Compiled F cy p) (hfull : ∀ b, Function.Surjective (cy b).enc)
    (q : (b : β) → Y b → (shape (κ b)).Code (Z b))
    (hq : Compiled (Fetcher.ext F) (fun c => cz c.1)
      (fun c => q c.1 (fullDec (cy c.1) (hfull c.1) c.2))) :
    Compiled F cz (fun b => p b >>= q b) :=
  Compiled.bind F hp q hq.run hq.ppt fun b y => by
    rw [hq.exact (b, word (cy b) y)]
    change word (cz b) <$> F.interp b (q b (fullDec (cy b) (hfull b) (word (cy b) y))) = _
    rw [fullDec_word]

/-! ### Total index families -/

/-- Position `j` clamped into `Fin m` (`0` out of range). -/
def clampFin (m : ℕ) (hm : 0 < m) (j : ℕ) : Fin m := ⟨if j < m then j else 0, by split <;> omega⟩

theorem clampFin_val (m : ℕ) (hm : 0 < m) (j : Fin m) : clampFin m hm j.val = j :=
  Fin.ext (by simp [clampFin, j.isLt])

theorem n_pos (k : ℕ) : 0 < n k := Nat.succ_pos k

/-- The group at position `j`. -/
def groupAt (k j : ℕ) : Fin (n k) := clampFin (n k) (n_pos k) j

theorem groupCode_word (k : ℕ) (g : Fin (n k)) : word (groupCode k) g = bitIndex (Nat.clog 2 (n k)) g := by
  rw [index_exact]
  rfl

/-- The group word at a unary position is polynomial time. -/
theorem groupAt_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word (groupCode (k x)) (groupAt (k x) (j x))) e encBits := by
  have hn := n_ppt.comp hk
  have h := (unary_lt' hj hn).ite hj (const 0)
  refine (index_lift (indexWidth hn) h).of_enc_eq fun x => ?_
  rw [groupCode_word]
  simp [groupAt, clampFin]

/-- A group index word is polynomial time when its value is a polynomial-time unary number. -/
theorem group_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {g : (x : I) → Fin (n (k x))}
    (hk : ComputableInPolyTime k e encUnary) (hg : ComputableInPolyTime (fun x => (g x).val) e encUnary) :
    ComputableInPolyTime (fun x => word (groupCode (k x)) (g x)) e encBits := by
  refine (groupAt_ppt hk hg).of_enc_eq fun x => ?_
  rw [groupAt, clampFin_val]

theorem card_digit : Fintype.card Layout.Digit = 4 := by simp [Layout.Digit]

/-- The branch at position `j` (base-two order, `digitEquiv`), clamped modulo four. -/
def digitAt (j : ℕ) : Layout.Digit := digitEquiv.symm ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

theorem digit_index : ∀ t : Fin 4, word digitCode (digitEquiv.symm t) = bitIndex 2 t.val := by
  decide

theorem digitAt_word (j : ℕ) : word digitCode (digitAt j) = bitIndex 2 (j % 4) :=
  digit_index _

theorem digitAt_ppt {I : Type} {e : I ↪ List Bool} {j : I → ℕ}
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word digitCode (digitAt (j x))) e encBits := by
  refine (index_lift (const 2) (unary_mod' hj (const 4))).of_enc_eq fun x => ?_
  rw [digitAt_word]

theorem digitEnum_symm (t : Fin (Fintype.card Layout.Digit)) : digitEnum.symm t = digitAt t.val := by
  have ht : t.val < 4 := card_digit ▸ t.isLt
  rw [digitEnum_eq]
  simp only [digitAt, Equiv.symm_trans_apply]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt ht]
  rfl

theorem digitEnum_val (a : Layout.Digit) : (digitEnum a : ℕ) = (digitEquiv a : ℕ) := rfl

theorem finEnum_val (m : ℕ) (x : Fin m) : (finEnum m x : ℕ) = x := rfl

theorem finEnum_symm (m : ℕ) (hm : 0 < m) (j : Fin (Fintype.card (Fin m))) :
    (finEnum m).symm j = clampFin m hm j.val := by
  have hj : j.val < m := lt_of_lt_of_eq j.isLt (Fintype.card_fin m)
  exact Fin.ext (by simp [finEnum, clampFin, hj])

/-! ### Tuple words -/

/-- **A tuple word is a loop over the positions.** -/
theorem pi_flatMap {X : Type} (c : BitCode X) {m : ℕ} (v : Fin m → X) (f : ℕ → List Bool)
    (hf : ∀ j : Fin m, f j = word c (v j)) :
    (List.range m).flatMap f = word (c.pi m) v := by
  rw [QromOT.BatchOT.Global.SimQPT.packed_vector, List.flatMap_def, List.map_range_eq_ofFn,
    ← List.ofFn_eq_map]
  exact congrArg _ (congrArg List.ofFn (funext hf))

/-- The loop over the positions is polynomial time. -/
theorem loop_ppt {I : Type} {e : I ↪ List Bool} {m : I → ℕ} {f : I × ℕ → List Bool}
    (hm : ComputableInPolyTime m e encUnary)
    (hf : ComputableInPolyTime f (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun x => (List.range (m x)).flatMap (fun j => f (x, j))) e encBits :=
  flatMapToBitsWithInput (ComputableInPolyTime.range.comp hm) hf

/-- **The block of an element** in a tuple transported along an enumeration. -/
theorem block_transfer {X ι : Type} (c : BitCode X) {m : ℕ} (en : ι ≃ Fin m) (v : ι → X) (x : ι) :
    blockWord c.width (en x) (word ((c.pi m).transfer (Equiv.arrowCongr en (Equiv.refl X))) v) =
      word c (v x) := by
  change blockWord c.width (en x) (word (c.pi m) (Equiv.arrowCongr en (Equiv.refl X) v)) = _
  rw [block_pi]
  simp [Equiv.arrowCongr_apply]

end BodyAux

end QromOT.BatchOT.Grouped.Lattice.Certified
