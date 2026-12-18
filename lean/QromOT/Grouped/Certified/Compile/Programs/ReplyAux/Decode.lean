import QromOT.Grouped.Certified.Compile.Gather

/-! # X1p2b: sequencing through full codes

`Compiled.bind` feeds the continuation the *word* of the first result, and asks for a raw
program on every word. When the first result has a **full** code (every word of the right width
is a code: `Wire.Full`), the raw program can be the continuation compiled over the index extended
by that word, run on the decoded value `fullDec c w`:

* `fullDec c hc w`: the value whose code is `w` cut or padded with zeros to the width of `c`;
  no choice is involved (`BitCode.dec` of the padded word, which is `some` by fullness);
* `fullDec_word`: on a canonical word it returns the coded value;
* `word_fullDec`, `fullDec_ppt`: its code word is `padTo` of the input word, so every code word of
  a decoded value is polynomial time in the extended index.

`ReplyAux.bindFull` is `Compiled.bind` with this continuation, and `ReplyAux.fetchThen` a fetch
followed by a continuation (every answer code is full, `answer_full`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (HasWidth)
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

/-! ### Sequencing -/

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

end QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
