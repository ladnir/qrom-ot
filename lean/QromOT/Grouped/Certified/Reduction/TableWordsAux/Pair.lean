import QromOT.Grouped.Certified.Reduction.TableAux.Words

/-! # X4w (pair): X4o's word pair of a programmed entry, in uniform polynomial time

A programmed entry word is `setupEntry k ⟨x, v⟩ = fetchWord k x ++ answer` (`setupEntry_eq`), the
answer being the value word `valueWord k x v` padded with zeros to `answerSize k`
(`valueWord_eq_answerPart`). The word pair `entryPair k ⟨x, v⟩ = (fetchWord k x, valueWord k x v)`
is therefore read off the entry word by

* splitting at the format address width `fetchWidth k` (polynomial time in unary,
  `addressWidth_ppt` at the format session), and
* cutting the answer part to the answer width of the purpose whose tag heads the word
  (`answerWidthOf`: a case split over the twelve purposes, each a tag comparison).

**`entryPair_words`** is the `pair` field shared by the honest-slot `TableWords` and the sender
`SenderWords`, verbatim.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FourWay

namespace TableWords

/-- The width of a format address word (`fetchWord_length`). -/
abbrev fetchWidth (k : ℕ) : ℕ := (@encoding Unit formatSession k).address.width

theorem fetchWidth_ppt : ComputableInPolyTime fetchWidth encUnary encUnary :=
  @addressWidth_ppt Unit formatSession

/-- The answer width of the first purpose of `l` whose tag heads the word `p.2`. -/
def answerWidthOf : List Purpose → ℕ × List Bool → ℕ
  | [], _ => 0
  | d :: l, p =>
    if decide (tagKey p.2 = tagWord (purposeIndex d)) then (answerCode p.1 d).width
    else answerWidthOf l p

theorem answerWidthOf_ppt (l : List Purpose) :
    ComputableInPolyTime (answerWidthOf l) (encProd encUnary encBits) encUnary := by
  induction l with
  | nil => exact const 0
  | cons d l ih =>
    have hk := fst encUnary encBits
    have hw := snd encUnary encBits
    have hc : ComputableInPolyTime (fun p : ℕ × List Bool =>
        decide (tagKey p.2 = tagWord (purposeIndex d))) (encProd encUnary encBits) encBool :=
      decide_eq' (bitsTakeWithInput hw (const _)) (const _)
    exact hc.ite ((answerWidth d).comp hk) ih

theorem answerWidthOf_eq (k : ℕ) (w : List Bool) (d : Purpose)
    (hw : tagKey w = tagWord (purposeIndex d)) :
    ∀ l : List Purpose, d ∈ l → answerWidthOf l (k, w) = (answerCode k d).width
  | [], h => absurd h List.not_mem_nil
  | e :: l, h => by
    by_cases he : d = e
    · subst he
      simp [answerWidthOf, hw]
    · have hne : tagKey w ≠ tagWord (purposeIndex e) := fun h' =>
        he (tagWord_injective (hw.symm.trans h'))
      simp only [answerWidthOf, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact answerWidthOf_eq k w d hw l ((List.mem_cons.mp h).resolve_left he)

/-- **The word pair of an entry word**: the address part and the cut answer part. -/
def pairOf (p : ℕ × List Bool) : List Bool × List Bool :=
  (p.2.take (fetchWidth p.1), (p.2.drop (fetchWidth p.1)).take (answerWidthOf purposes p))

theorem pairOf_ppt : ComputableInPolyTime pairOf (encProd encUnary encBits) (encProd encBits encBits) := by
  have hk := fst encUnary encBits
  have hw := snd encUnary encBits
  have hA := fetchWidth_ppt.comp hk
  exact (bitsTakeWithInput hw hA).prod
    (bitsTakeWithInput (bitsDropWithInput hw hA) (answerWidthOf_ppt purposes))

theorem tagKey_setupEntry (k : ℕ) (d : Purpose) (x : (shape k).Input d) (v : (shape k).Answer d) :
    tagKey (setupEntry k ⟨⟨d, x⟩, v⟩) = tagWord (purposeIndex d) := by
  rw [setupEntry_eq, fetchWord_eq, tagKey]
  simp only [List.append_assoc]
  exact List.take_left' (length_tagWord _)

/-- **Exactness**: on an entry word `pairOf` is X4o's word pair. -/
theorem pairOf_setupEntry (k : ℕ) (e : Wire.Entry k) :
    pairOf (k, setupEntry k e) = entryPair k e := by
  obtain ⟨⟨d, x⟩, v⟩ := e
  have hA : (fetchWord k ⟨d, x⟩).length = fetchWidth k := fetchWord_length k _
  have hW : answerWidthOf purposes (k, setupEntry k ⟨⟨d, x⟩, v⟩) = (answerCode k d).width :=
    answerWidthOf_eq k _ d (tagKey_setupEntry k d x v) purposes (mem_purposes d)
  simp only [pairOf, hW]
  rw [setupEntry_eq, List.take_left' hA, List.drop_left' hA, entryPair, valueWord_eq_answerPart]
  rfl

end TableWords

/-- **The `pair` field of the slot certificates** (`HonestCert.TableWords.pair`,
`SenderCert.SenderWords.pair`): entry words convert to X4o's word pairs in uniform polynomial
time. -/
theorem entryPair_words : ∃ pair : ℕ × List Bool → List Bool × List Bool,
    ComputableInPolyTime pair (encProd encUnary encBits) (encProd encBits encBits) ∧
      ∀ k (e : Wire.Entry k), pair (k, setupEntry k e) = TableWords.entryPair k e :=
  ⟨TableWords.pairOf, TableWords.pairOf_ppt, TableWords.pairOf_setupEntry⟩

end QromOT.BatchOT.Grouped.Lattice.Certified
