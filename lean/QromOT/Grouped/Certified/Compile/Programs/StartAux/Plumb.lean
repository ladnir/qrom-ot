import QromOT.Grouped.Certified.Compile.Gather
import QromOT.Grouped.Certified.Compile.Kernel.Layout
import QromOT.Grouped.Certified.Honest.StateAux.TapeSlots
import QromOT.Efficiency.Honest.Index

/-! # X1p1/X1p4 helpers: full decoding, sequencing, recoding, group positions, slots

The same conventions as X1p2b (`ReplyAux.Decode`), repeated here because the program packages
were written in parallel:

* `fullDec c hc w`: the value of a full code whose code is `w` cut or padded to the width
  (`fullDec_word`, `word_fullDec`, `fullDec_ppt`);
* `StartAux.bindFull`: `Compiled.bind` whose continuation is compiled over the index extended by
  the word of the first result, at the decoded value; `StartAux.fetchThen`: a fetch followed by
  such a continuation (every answer code is full, `answer_full`);
* `Compiled.recode`: change the output code to one with the same words;
* `groupAt k j`: the group at a natural position (clamped), the total read family for a gather
  over `G = Fin (n k)` in the order `finEnum (n k)` (`finEnum_symm_groupAt`, `groupAt_ppt`);
* `word_finEnum`: a tuple over `Fin m` transported along `finEnum m` has the word of the tuple;
* `slot_ppt`: the word of a field of a tape, from the word of the tape (`State.Slot`);
* `fieldAt`: the block of a group in a tuple over the groups (`fieldAt_exact`, `fieldAt_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.StartAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (HasWidth)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → ixWord
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_exact index_lift indexWidth)
open QromOT.BatchOT.Global.RegevField (indexValue indexValue_ppt indexValue_fin)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi)
open FS.Growing FourWay

/-! ### Padding and the full decoder -/

/-- The first `n` bits of `l`, padded with zeros. -/
def padTo (n : ℕ) (l : List Bool) : List Bool := (l ++ List.replicate n false).take n

theorem padTo_eq (n : ℕ) (l : List Bool) :
    padTo n l = List.ofFn fun j : Fin n => l.getD j false := by
  apply List.ext_getElem
  · simp [padTo]
  intro j h₁ h₂
  simp only [padTo, List.getElem_take, List.getElem_ofFn]
  by_cases hz : j < l.length
  · simp [List.getElem_append_left hz, List.getD, List.getElem?_eq_getElem hz]
  · have hge : l.length ≤ j := Nat.le_of_not_gt hz
    simp [List.getElem_append_right hge, List.getD, List.getElem?_eq_none hge]

theorem padTo_ppt {β : Type} {j : β ↪ List Bool} {n : β → ℕ} {w : β → List Bool}
    (hn : ComputableInPolyTime n j encUnary) (hw : ComputableInPolyTime w j encBits) :
    ComputableInPolyTime (fun b => padTo (n b) (w b)) j encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hw ((ComputableInPolyTime.bitsReplicate false).comp hn)) hn

section Full
variable {X : Type} (c : BitCode X)

/-- The bits of a word, cut or padded to the width of `c`. -/
def padBits (w : List Bool) : Fin c.width → Bool := fun j => w.getD j false

variable (hc : Wire.Full c)
include hc

theorem dec_isSome (w : List Bool) : (c.dec (padBits c w)).isSome := by
  obtain ⟨x, hx⟩ := hc (padBits c w)
  rw [← hx, c.dec_enc]
  rfl

/-- **The decoder of a full code**: the value coded by the word cut or padded to the width. -/
def fullDec (w : List Bool) : X := (c.dec (padBits c w)).get (dec_isSome c hc w)

theorem enc_fullDec (w : List Bool) : c.enc (fullDec c hc w) = padBits c w :=
  c.enc_dec _ _ (Option.some_get _).symm

theorem word_fullDec (w : List Bool) : word c (fullDec c hc w) = padTo c.width w := by
  change List.ofFn (c.enc _) = _
  rw [enc_fullDec, padTo_eq]
  rfl

theorem fullDec_word (x : X) : fullDec c hc (word c x) = x := by
  apply c.enc.inj'
  change c.enc _ = c.enc x
  rw [enc_fullDec]
  funext j
  change (List.ofFn (c.enc x)).getD j false = _
  simp [List.getD]

end Full

/-- The code word of a decoded value is polynomial time in the index. -/
theorem fullDec_ppt {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (hw : HasWidth c)
    (hc : ∀ k, Wire.Full (c k)) {β : Type} {j : β ↪ List Bool} {κ : β → ℕ}
    (hκ : ComputableInPolyTime κ j encUnary) {w : β → List Bool}
    (hw' : ComputableInPolyTime w j encBits) :
    ComputableInPolyTime (fun b => word (c (κ b)) (fullDec (c (κ b)) (hc (κ b)) (w b))) j
      encBits := by
  simp only [word_fullDec]
  exact padTo_ppt (hw.comp hκ) hw'

/-! ### Sequencing and recoding -/

variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ)

/-- The fetcher over the index extended by a word. -/
abbrev ext : Fetcher Op (encProd i encBits) (fun b : α × List Bool => κ b.1) :=
  F.comap (encProd i encBits) Prod.fst (ComputableInPolyTime.fst i encBits)

/-- **Sequencing through a full code**: the continuation is compiled over the index extended by
the word of the first result, at the decoded value. -/
def bindFull {Y Z : α → Type} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F cy p)
    (hfull : ∀ a, Wire.Full (cy a))
    (q : (a : α) → Y a → (shape (κ a)).Code (Z a))
    (hq : Compiled (ext F) (fun b => cz b.1)
      (fun b => q b.1 (fullDec (cy b.1) (hfull b.1) b.2))) :
    Compiled F cz (fun a => p a >>= q a) :=
  Compiled.bind F hp q hq.run hq.ppt fun a y => by
    rw [hq.exact (a, word (cy a) y)]
    change _ <$> F.interp a (q a (fullDec (cy a) (hfull a) (word (cy a) y))) = _
    rw [fullDec_word]

/-- **A fetch followed by a continuation** compiled over the index extended by the answer word. -/
def fetchThen (hκ : ComputableInPolyTime κ i encUnary) (d : Purpose)
    (x : (a : α) → (shape (κ a)).Input d)
    (hx : ComputableInPolyTime (fun a => word (inputCode (κ a) d) (x a)) i encBits)
    {Z : α → Type} {cz : (a : α) → BitCode (Z a)}
    (q : (a : α) → (shape (κ a)).Answer d → (shape (κ a)).Code (Z a))
    (hq : Compiled (ext F) (fun b => cz b.1)
      (fun b => q b.1 (fullDec (answerCode (κ b.1) d) (answer_full (κ b.1) d) b.2))) :
    Compiled F cz (fun a => Reads.fetch (shape (κ a)) d (x a) >>= q a) :=
  bindFull F (Compiled.fetch F hκ d x hx) (fun a => answer_full (κ a) d) q hq

/-- The decoded answer word is polynomial time in the extended index. -/
theorem answerDec_ppt (hκ : ComputableInPolyTime κ i encUnary) (d : Purpose) :
    ComputableInPolyTime (fun b : α × List Bool => word (answerCode (κ b.1) d)
      (fullDec (answerCode (κ b.1) d) (answer_full (κ b.1) d) b.2)) (encProd i encBits) encBits :=
  fullDec_ppt (c := fun k => answerCode k d) (answerWidth d) (fun k => answer_full k d)
    (hκ.comp (ComputableInPolyTime.fst i encBits)) (ComputableInPolyTime.snd i encBits)

/-- **Change the output code** to one with the same words (the same word program). -/
def recode {Y : α → Type} {c c' : (a : α) → BitCode (Y a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F c p)
    (h : ∀ a y, word (c a) y = word (c' a) y) : Compiled F c' p where
  run := hp.run
  ppt := hp.ppt
  exact a := by
    rw [hp.exact a]
    exact congrArg (· <$> _) (funext (h a))

/-! ### Tuples over `Fin m` in the canonical order -/

/-- A tuple over `Fin m` transported along `finEnum m` has the word of the plain tuple. -/
theorem word_finEnum {X : Type} (c : BitCode X) (m : ℕ) (f : Fin m → X) :
    word ((c.pi (Fintype.card (Fin m))).transfer (Equiv.arrowCongr (finEnum m) (Equiv.refl X))) f =
      word (c.pi m) f := by
  rw [Wire.word_transfer, word_pi, word_pi, List.ofFn_congr (Fintype.card_fin m)]
  simp [Equiv.arrowCongr, finEnum]

theorem n_pos (k : ℕ) : 0 < n k := Nat.succ_pos k

/-- The group at a natural position (`0` out of range). -/
def groupAt (k j : ℕ) : Fin (n k) := ⟨if j < n k then j else 0, by split <;> simp_all [n_pos]⟩

theorem finEnum_symm_groupAt (k : ℕ) (j : Fin (Fintype.card (Fin (n k)))) :
    (finEnum (n k)).symm j = groupAt k j := by
  have hj : j.val < n k := lt_of_lt_of_eq j.isLt (Fintype.card_fin _)
  exact Fin.ext (by simp [finEnum, groupAt, hj])

theorem groupCode_word (k : ℕ) (g : Fin (n k)) :
    word (groupCode k) g = ixWord (Nat.clog 2 (n k)) g := by
  rw [index_exact]
  rfl

/-- The group word at a unary position is polynomial time. -/
theorem groupAt_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => word (groupCode (k x)) (groupAt (k x) (j x))) e encBits := by
  have hn := n_ppt.comp hk
  have h := (ComputableInPolyTime.unary_lt' hj hn).ite hj (ComputableInPolyTime.const 0)
  have e' : (fun x => word (groupCode (k x)) (groupAt (k x) (j x))) =
      fun x => ixWord (Nat.clog 2 ((n ∘ k) x)) (if decide (j x < (n ∘ k) x) = true then j x else 0) := by
    funext x
    rw [groupCode_word]
    simp [groupAt]
  rw [e']
  exact index_lift (indexWidth hn) h

/-! ### Fields of tapes and of tuples over the groups -/

/-- **The word of a tape field** is polynomial time when the word of the tape is. -/
theorem slot_ppt {M Fd : ℕ → Type} {code : ∀ k, BitCode (M k)} (s : State.Slot code Fd)
    {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {m : (x : I) → M (k x)}
    (hk : ComputableInPolyTime k e encUnary)
    (hm : ComputableInPolyTime (fun x => word (code (k x)) (m x)) e encBits) :
    ComputableInPolyTime (fun x => word (s.field (k x)) (s.get (k x) (m x))) e encBits := by
  have h := s.slice_ppt hk hm
  have e' : (fun x => QromOT.BatchOT.Global.HonestQPTFrame.slice (word (code (k x)) (m x))
      (s.off (k x)) (s.field (k x)).width) =
      fun x => word (s.field (k x)) (s.get (k x) (m x)) :=
    funext fun x => s.slice_word (k x) (m x)
  rwa [e'] at h

/-- The block of group `g` (given by its word) in a tuple word over the groups. -/
def fieldAt (k w : ℕ) (tw gw : List Bool) : List Bool := blockWord w (indexValue (n k) gw) tw

theorem fieldAt_exact {X : Type} (c : BitCode X) (k : ℕ) (v : Fin (n k) → X) (g : Fin (n k)) :
    fieldAt k c.width (word (c.pi (n k)) v) (word (groupCode k) g) = word c (v g) := by
  have hg : indexValue (n k) (word (groupCode k) g) = g := indexValue_fin _ _ _ g
  unfold fieldAt
  rw [hg]
  exact block_pi c v g

theorem fieldAt_ppt {I : Type} {e : I ↪ List Bool} {k w : I → ℕ} {tw gw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (htw : ComputableInPolyTime tw e encBits) (hgw : ComputableInPolyTime gw e encBits) :
    ComputableInPolyTime (fun x => fieldAt (k x) (w x) (tw x) (gw x)) e encBits :=
  blockWord_ppt hw (indexValue_ppt (n_ppt.comp hk) hgw) htw

end QromOT.BatchOT.Grouped.Lattice.Certified.StartAux
