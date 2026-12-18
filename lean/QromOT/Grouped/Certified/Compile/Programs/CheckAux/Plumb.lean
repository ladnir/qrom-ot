import QromOT.Grouped.Certified.Compile.Gather
import QromOT.Grouped.Certified.Compile.Kernel.Layout
import QromOT.Efficiency.Honest.Index

/-! # X1p3 helpers: decoding, the dependent bind, index words and block reads

Shared by the compiled `decrypt` and `check` (X1p3). The same conventions as X1p2a:

* `fullDec c h w`: an arbitrary word read as a value of the full code `c` (first `c.width` bits,
  zeros past the end). On a code word it inverts `word c` (`fullDec_word`); its word is the
  normalized prefix (`word_fullDec`), so it is polynomial time (`fullDec_ppt`).
* `bindD`: `Compiled.bind` whose continuation is compiled over the index extended by the raw word
  of the first result, read back with `fullDec`; `fetchThen` is `bindD` after one fetch.
* `clampFin`, `groupAt`, `checkAt`: total index families over `ℕ` for `Compiled.gather` over
  `Fin (n k)` and `Fin (count k)`, with their words.
* `blockWord_append`, `getD_append_left`: reads in the prefix of a word.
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
open FourWay.LayoutKernel (blockWord)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → bitIndex
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_exact index_lift indexWidth)

namespace CheckAux

/-! ### Full codes: reading arbitrary words -/

/-- An arbitrary word read with a full code: its first `width` bits, zeros past the end. -/
def fullDec {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (w : List Bool) : X :=
  Function.surjInv h (fun t => w.getD t false)

theorem fullDec_word {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (x : X) :
    fullDec c h (word c x) = x := by
  apply c.enc.injective
  rw [fullDec, Function.surjInv_eq h]
  funext t
  change (List.ofFn (c.enc x)).getD t false = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The first `m` bits of a word, padded with zeros. -/
def normWord (m : ℕ) (w : List Bool) : List Bool := emit m (fun t => w.getD t false)

theorem word_fullDec {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (w : List Bool) :
    word c (fullDec c h w) = normWord c.width w := by
  change List.ofFn (c.enc (fullDec c h w)) = _
  rw [fullDec, Function.surjInv_eq h, normWord, emit, List.map_range_eq_ofFn]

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
abbrev ext (F : Fetcher Op e κ) :
    Fetcher Op (encProd e encBits) (fun c : β × List Bool => κ c.1) :=
  F.comap (encProd e encBits) Prod.fst (ComputableInPolyTime.fst e encBits)

theorem ext_orders {F : Fetcher Op e κ} (hF : F.Orders) : (ext F).Orders :=
  hF.comap _ _ _

/-- **Sequencing with a typed continuation**: the continuation is compiled over the index
extended by the raw word of the first result, which it reads with the full code `cy`. -/
def bindD (F : Fetcher Op e κ) {Y Z : β → Type} {cy : (b : β) → BitCode (Y b)}
    {cz : (b : β) → BitCode (Z b)} {p : (b : β) → (shape (κ b)).Code (Y b)}
    (hp : Compiled F cy p) (hfull : ∀ b, Function.Surjective (cy b).enc)
    (q : (b : β) → Y b → (shape (κ b)).Code (Z b))
    (hq : Compiled (ext F) (fun c => cz c.1)
      (fun c => q c.1 (fullDec (cy c.1) (hfull c.1) c.2))) :
    Compiled F cz (fun b => p b >>= q b) :=
  Compiled.bind F hp q hq.run hq.ppt fun b y => by
    rw [hq.exact (b, word (cy b) y)]
    change word (cz b) <$> F.interp b (q b (fullDec (cy b) (hfull b) (word (cy b) y))) = _
    rw [fullDec_word]

/-- One fetch, then a continuation compiled over the index extended by the answer word. -/
def fetchThen (F : Fetcher Op e κ) (hκ : ComputableInPolyTime κ e encUnary) (d : Purpose)
    (x : (b : β) → (shape (κ b)).Input d)
    (hx : ComputableInPolyTime (fun b => word (inputCode (κ b) d) (x b)) e encBits)
    {Z : β → Type} {cz : (b : β) → BitCode (Z b)}
    (q : (b : β) → (shape (κ b)).Answer d → (shape (κ b)).Code (Z b))
    (hq : Compiled (ext F) (fun c => cz c.1)
      (fun c => q c.1 (fullDec (answerCode (κ c.1) d) (answer_full (κ c.1) d) c.2))) :
    Compiled F cz (fun b => Reads.fetch (shape (κ b)) d (x b) >>= q b) :=
  bindD F (Compiled.fetch F hκ d x hx) (fun b => answer_full (κ b) d) q hq

/-- The word of a fetched answer, read back at the extended index, is polynomial time. -/
theorem answer_ppt (hκ : ComputableInPolyTime κ e encUnary) (d : Purpose) :
    ComputableInPolyTime (fun c : β × List Bool =>
      word (answerCode (κ c.1) d) (fullDec (answerCode (κ c.1) d) (answer_full (κ c.1) d) c.2))
      (encProd e encBits) encBits :=
  fullDec_ppt (fun b => answerCode (κ b) d) (fun b => answer_full (κ b) d)
    ((answerWidth d).comp hκ)

/-! ### Total index families -/

/-- Position `j` clamped into `Fin m` (`0` out of range). -/
def clampFin (m : ℕ) (hm : 0 < m) (j : ℕ) : Fin m := ⟨if j < m then j else 0, by split <;> omega⟩

theorem clampFin_val (m : ℕ) (hm : 0 < m) (j : Fin m) : clampFin m hm j.val = j :=
  Fin.ext (by simp [clampFin, j.isLt])

theorem finEnum_symm (m : ℕ) (hm : 0 < m) (j : Fin (Fintype.card (Fin m))) :
    (finEnum m).symm j = clampFin m hm j.val := by
  have hj : j.val < m := lt_of_lt_of_eq j.isLt (Fintype.card_fin m)
  exact Fin.ext (by simp [finEnum, clampFin, hj])

theorem n_pos (k : ℕ) : 0 < n k := Nat.succ_pos k

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; omega

/-- The group at position `j`. -/
def groupAt (k j : ℕ) : Fin (n k) := clampFin (n k) (n_pos k) j

/-- The check at position `j`. -/
def checkAt (k j : ℕ) : Fin (count k) := clampFin (count k) (count_pos k) j

theorem finCode_word (m : ℕ) (g : Fin m) :
    word (BitCode.fin m (Nat.clog 2 m) (Nat.le_pow_clog Nat.one_lt_two _)) g =
      bitIndex (Nat.clog 2 m) g := by
  rw [index_exact]
  rfl

theorem clamp_ppt {I : Type} {e : I ↪ List Bool} {m : ℕ → ℕ} (hm' : ∀ k, 0 < m k)
    (hmp : ComputableInPolyTime m encUnary encUnary) {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word (BitCode.fin (m (k x)) (Nat.clog 2 (m (k x)))
      (Nat.le_pow_clog Nat.one_lt_two _)) (clampFin (m (k x)) (hm' (k x)) (j x))) e encBits := by
  have hn := hmp.comp hk
  have h := (unary_lt' hj hn).ite hj (const 0)
  refine (index_lift (indexWidth hn) h).of_enc_eq fun x => ?_
  rw [finCode_word]
  simp [clampFin]

/-- The group word at a unary position is polynomial time. -/
theorem groupAt_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word (groupCode (k x)) (groupAt (k x) (j x))) e encBits :=
  clamp_ppt n_pos n_ppt hk hj

/-- The check-index word at a unary position is polynomial time. -/
theorem checkAt_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word (checkIxCode (k x)) (checkAt (k x) (j x))) e encBits :=
  clamp_ppt count_pos Wire.count_ppt hk hj

/-! ### Reads in a prefix -/

theorem blockWord_append (w i : ℕ) (x y : List Bool) (h : w * i + w ≤ x.length) :
    blockWord w i (x ++ y) = blockWord w i x := by
  unfold blockWord
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem getD_append_left (x y : List Bool) (t : ℕ) (h : t < x.length) :
    (x ++ y).getD t false = x.getD t false := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ h, List.getElem_append_left h]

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

/-- **The word of a gathered tuple over `Fin m`** is the plain tuple word. -/
theorem gather_word {X : Type} (c : BitCode X) (m : ℕ) (y : Fin m → X) :
    word ((c.pi (Fintype.card (Fin m))).transfer
      (Equiv.arrowCongr (finEnum m) (Equiv.refl X))) y = word (c.pi m) y := by
  change word (c.pi (Fintype.card (Fin m))) (Equiv.arrowCongr (finEnum m) (Equiv.refl X) y) = _
  rw [FourWay.LayoutKernel.pi_cast_word c (Fintype.card_fin m).symm]
  congr 1

end CheckAux

end QromOT.BatchOT.Grouped.Lattice.Certified
