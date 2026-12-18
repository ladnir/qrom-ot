import QromOT.Grouped.Certified.Sender.BootProofAux.Memory

/-! # X4b′ (keys): the challenge rows and the programmed keys, as words

The boot patch programs, at index `(g, a')`, the key
`K (g, a') = F (swap b (choice g) a') g` with
`F c g = if c = a then ch.2 g else if c ∈ A then pubKey (ch.1 g) (coins c g) else cols c g`
(`Switch.permute`, `Function.update`, `Switch.columns`). At fixed slots `b, A, a` and a fixed
digit `a'`, the word of `K (g, a')` is selected by the choice digit of `g` among four candidate
words, each built from the challenge word, the coins and the columns.

* `matW`, `colW`: the challenge matrix and column of a row (`matW_tape`, `colW_tape`).
* `selW`: selection by a digit word (`selW_word`, `selW_ppt`).
* `KW`: the programmed key word (`KW_tape`, `KW_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word HasWidth width_pi width_prod)
open QromOT.BatchOT.Global.RegevField (emit emit_word emit_ppt)
open LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branches_block)
open StartAux (groupAt)
open SenderMachine (digitList mem_digitList)
open Cslib.BitString (listRow)
open FS.Growing

/-! ### Challenge rows -/

/-- The challenge matrix of row `i`. -/
def matW (k : ℕ) (cw : List Bool) (i : ℕ) : List Bool :=
  emit (aSize k) fun j => (listRow (rowSize k) i cw).getD j false

/-- The challenge column key of row `i`. -/
def colW (k : ℕ) (cw : List Bool) (i : ℕ) : List Bool :=
  emit (keySize k) fun j => (listRow (rowSize k) i cw).getD (aSize k + j) false

theorem matW_tape {k : ℕ} (cw : List Bool) {i : ℕ} (hi : i < n k) :
    matW k cw i = word (bitsCode (aSize k)) ((challengeOf k cw).1 (groupAt k i)) := by
  have h : listRow (rowSize k) i cw = listRow (rowSize k) (groupAt k i : ℕ) cw := by
    rw [groupAt_val hi]
  rw [matW, emit_word, h]
  rfl

theorem colW_tape {k : ℕ} (cw : List Bool) {i : ℕ} (hi : i < n k) :
    colW k cw i = word (bitsCode (keySize k)) ((challengeOf k cw).2 (groupAt k i)) := by
  have h : listRow (rowSize k) i cw = listRow (rowSize k) (groupAt k i : ℕ) cw := by
    rw [groupAt_val hi]
  rw [colW, emit_word, h]
  rfl

section RowPPT
variable {X : Type} {e : X ↪ List Bool} {k : X → ℕ} {cw : X → List Bool} {i : X → ℕ}
  (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime cw e encBits)
  (hi : ComputableInPolyTime i e encUnary)
include hk hc hi

theorem rowSize_ppt' : ComputableInPolyTime (fun x => rowSize (k x)) e encUnary :=
  (unary_add' (aSize_ppt.comp hk) (keySize_ppt.comp hk)).of_enc_eq fun _ => rfl

theorem matW_ppt : ComputableInPolyTime (fun x => matW (k x) (cw x) (i x)) e encBits := by
  have p := fst e encUnary
  have j := snd e encUnary
  exact emit_ppt (aSize_ppt.comp hk) (bitsGetDWithInput (bitsRowWithInput
    (rowSize_ppt' (hk.comp p) (hc.comp p) (hi.comp p)) (hi.comp p) (hc.comp p)) j false)

theorem colW_ppt : ComputableInPolyTime (fun x => colW (k x) (cw x) (i x)) e encBits := by
  have p := fst e encUnary
  have j := snd e encUnary
  exact emit_ppt (keySize_ppt.comp hk) (bitsGetDWithInput (bitsRowWithInput
    (rowSize_ppt' (hk.comp p) (hc.comp p) (hi.comp p)) (hi.comp p) (hc.comp p))
    (unary_add' (aSize_ppt.comp (hk.comp p)) j) false)

end RowPPT

/-! ### Selection by a digit word -/

/-- The word `F e` of the digit `e` whose word is `dw`. -/
def selW (dw : List Bool) (F : Layout.Digit → List Bool) : List Bool :=
  digitList.foldr (fun e acc => if dw = word digitCode e then F e else acc) (F 0)

theorem selW_word (d : Layout.Digit) (F : Layout.Digit → List Bool) :
    selW (word digitCode d) F = F d := by
  have key : ∀ l : List Layout.Digit, d ∈ l →
      l.foldr (fun e acc => if word digitCode d = word digitCode e then F e else acc) (F 0) = F d := by
    intro l
    induction l with
    | nil => intro h; exact absurd h List.not_mem_nil
    | cons y l ih =>
      intro h
      rw [List.foldr_cons]
      by_cases hy : d = y
      · rw [if_pos (congrArg _ hy), hy]
      · rw [if_neg fun e => hy ((word digitCode).injective e)]
        exact ih ((List.mem_cons.mp h).resolve_left hy)
  exact key digitList (mem_digitList d)

theorem selW_ppt {X : Type} {e : X ↪ List Bool} {dw : X → List Bool} {F : X → Layout.Digit → List Bool}
    (hd : ComputableInPolyTime dw e encBits) (hF : ∀ d, ComputableInPolyTime (fun x => F x d) e encBits) :
    ComputableInPolyTime (fun x => selW (dw x) (F x)) e encBits := by
  have key : ∀ l : List Layout.Digit, ComputableInPolyTime (fun x =>
      l.foldr (fun d acc => if dw x = word digitCode d then F x d else acc) (F x 0)) e encBits := by
    intro l
    induction l with
    | nil => exact hF 0
    | cons y l ih => exact ite_decide (decide_eq' hd (const _)) (hF y) ih
  exact key digitList

/-! ### The programmed keys -/

variable (Sid : Type) [Global.Session Sid]
variable (k Q : ℕ) (tw cw : List Bool)

/-- The hybrid column key of column `c`, row `i`. -/
def colAt (c : Layout.Digit) (i : ℕ) : List Bool :=
  blockWord (bitsCode (keySize k)).width i
    (blockWord ((bitsCode (keySize k)).pi (n k)).width (branchIndex (word digitCode c)) (colsS k Q tw))

/-- The key coins of column `c`, row `i`. -/
def coinAt (c : Layout.Digit) (i : ℕ) : List Bool :=
  blockWord (bitsCode (kcSize k)).width i (keyMemW k Q tw c)

/-- The key of column `c`, row `i` before the permutation. -/
def KcW (A : Finset Layout.Digit) (a c : Layout.Digit) (i : ℕ) : List Bool :=
  if c = a then colW k cw i
  else if c ∈ A then RegevWord.keyWord k (matW k cw i) (coinAt k Q tw c i)
  else colAt k Q tw c i

/-- **The programmed key** of index `(i, a')`. -/
def KW (b : Layout.Digit) (A : Finset Layout.Digit) (a : Layout.Digit) (i : ℕ) (a' : Layout.Digit) :
    List Bool :=
  selW (digitAt Sid k Q tw i) fun e => KcW k Q tw cw A a (Equiv.swap b e a') i

variable {Sid k Q}

theorem colAt_tape (t : SenderTape Sid k Q) (c : Layout.Digit) {i : ℕ} (hi : i < n k) :
    colAt k Q (tapeWord Sid k Q t) c i = word (bitsCode (keySize k)) (t.columns c (groupAt k i)) := by
  rw [colAt, colsS_tape]
  have h := branches_block ((bitsCode (keySize k)).pi (n k)) t.columns c
  rw [show word (TapeCode.columnsCode k) t.columns =
    word (Wire.branches ((bitsCode (keySize k)).pi (n k))) t.columns from rfl, h]
  conv_lhs => rw [← groupAt_val hi]
  exact block_pi (bitsCode (keySize k)) (t.columns c) (groupAt k i)

theorem coinAt_tape (t : SenderTape Sid k Q) (c : Layout.Digit) {i : ℕ} (hi : i < n k) :
    coinAt k Q (tapeWord Sid k Q t) c i = word (bitsCode (kcSize k)) (t.coins c (groupAt k i)) := by
  rw [coinAt, keyMemW_tape]
  conv_lhs => rw [← groupAt_val hi]
  exact block_pi (bitsCode (kcSize k)) (t.coins c) (groupAt k i)

theorem KcW_tape (t : SenderTape Sid k Q) (cw : List Bool) (A : Finset Layout.Digit) (a c : Layout.Digit)
    {i : ℕ} (hi : i < n k) :
    KcW k Q (tapeWord Sid k Q t) cw A a c i = word (bitsCode (keySize k))
      (Function.update (Switch.columns (S := shape k) (challengeOf k cw).1 A t.columns t.coins) a
        (challengeOf k cw).2 c (groupAt k i)) := by
  unfold KcW
  rw [Function.update_apply]
  by_cases h1 : c = a
  · rw [if_pos h1, if_pos h1, colW_tape cw hi]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : c ∈ A
    · rw [if_pos h2, matW_tape cw hi, coinAt_tape t c hi]
      simp only [Switch.columns, if_pos h2, Switch.honest]
      exact RegevWord.keyWord_exact k _ _
    · rw [if_neg h2]
      simp only [Switch.columns, if_neg h2]
      exact colAt_tape t c hi

/-- **The programmed key word of a tape** at index `(groupAt k i, a')`. -/
theorem KW_tape (t : SenderTape Sid k Q) (cw : List Bool) (b : Layout.Digit) (A : Finset Layout.Digit)
    (a : Layout.Digit) {i : ℕ} (hi : i < n k) (a' : Layout.Digit) :
    KW Sid k Q (tapeWord Sid k Q t) cw b A a i a' = word (bitsCode (keySize k))
      (Switch.permute (shape k) t.receiver.choice b
        (Function.update (Switch.columns (S := shape k) (challengeOf k cw).1 A t.columns t.coins) a
          (challengeOf k cw).2) (groupAt k i, a')) := by
  rw [KW, digitAt_tape t hi, selW_word]
  exact KcW_tape t cw A a _ hi

/-! ### Polynomial time -/

section PPT
variable {X : Type} {e : X ↪ List Bool} {k Q i : X → ℕ} {tw cw : X → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
  (ht : ComputableInPolyTime tw e encBits) (hc : ComputableInPolyTime cw e encBits)
  (hi : ComputableInPolyTime i e encUnary)
include hk hQ ht hc hi

theorem KcW_ppt (A : Finset Layout.Digit) (a c : Layout.Digit) :
    ComputableInPolyTime (fun x => KcW (k x) (Q x) (tw x) (cw x) A a c (i x)) e encBits := by
  have hs := (Wire.width_bits keySize_ppt : HasWidth fun k => bitsCode (keySize k)).comp hk
  have hr := (width_pi (Wire.width_bits keySize_ppt) n_ppt :
    HasWidth fun k => (bitsCode (keySize k)).pi (n k)).comp hk
  have hcol := blockWord_ppt hs hi (blockWord_ppt hr (const (branchIndex (word digitCode c))) (colsS_ppt hk hQ ht))
  have hcoin := blockWord_ppt ((Wire.width_bits kcSize_ppt : HasWidth fun k => bitsCode (kcSize k)).comp hk)
    hi (keyMemW_ppt hk hQ ht c)
  have hkey := RegevWord.keyWord_ppt hk (matW_ppt hk hc hi) hcoin
  exact ite_decide (const _) (colW_ppt hk hc hi) (ite_decide (const _) hkey hcol)

theorem KW_ppt (b : Layout.Digit) (A : Finset Layout.Digit) (a a' : Layout.Digit) :
    ComputableInPolyTime (fun x => KW Sid (k x) (Q x) (tw x) (cw x) b A a (i x) a') e encBits :=
  selW_ppt (digitAt_ppt hk hQ ht hi) fun _ => KcW_ppt hk hQ ht hc hi A a _

end PPT

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
