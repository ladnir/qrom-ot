import QromOT.Grouped.Certified.Compile.Core
import QromOT.Grouped.Certified.Seeded.ForeignPoly

/-! # X4o (words): the seeded part and the overlays of the classical table view

Word-level pieces of `Reduction/Table.lean`. All words are those of X1a (`fetchWord`,
`valueWord`): an address word is `tagWord (purposeIndex d) ++ word (inputCode k d) x ++ zeros`
(`fetchWord_eq`), a value word is `word (answerCode k d) v`.

* **Seeded part.** The seed of the explicit local family `polyHashes k` (W7b) is carried as a
  *bank*: for every purpose `d`, the pair (tag word of `d`, binary query descriptor
  `addressQuery … (c d ())`), the descriptor holding the widths, the modulus word and the
  coefficient words (`localQuery`, `bankOf`). `seedWord (bank, w)` looks the descriptor up by
  the tag prefix of `w`, evaluates it (`CertifiedHash.queryEval`, polynomial time by
  `polyTime_queryEval`) at the input part of `w` and pads the reply to the answer width.
  `seedWord_local`: on a fetch word it is the value word of the seeded table cell
  (`polyHashes_eval`). `foreignQuery` is the same descriptor for `polyForeign` (carried by
  the view, never read by an honest party).
* **Overlays.** A list of typed entries `⟨x, v⟩` is carried as the list of word pairs
  `(fetchWord k x, valueWord k x v)` (`entryPair`); `List.lookup` on it is first-match lookup
  (`lookup_pairs`: it is `List.dlookup` of the typed list).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)
open QromOT.BatchOT.CertifiedHash (QueryData queryEncoding queryEval queryReply addressQuery
  polyTime_queryEval)
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FourWay Seeded

namespace TableWords

/-! ### Padding -/

/-- The first `n` bits of `l`, padded with zeros. -/
def padWord (n : ℕ) (l : List Bool) : List Bool := (l ++ List.replicate n false).take n

theorem padWord_eq (n : ℕ) (l : List Bool) :
    padWord n l = List.ofFn fun j : Fin n => l.getD j false := by
  apply List.ext_getElem
  · simp [padWord]
  intro j h₁ h₂
  simp only [padWord, List.getElem_take, List.getElem_ofFn]
  by_cases hz : j < l.length
  · simp [List.getElem_append_left hz, List.getD, List.getElem?_eq_getElem hz]
  · have hge : l.length ≤ j := Nat.le_of_not_gt hz
    simp [List.getElem_append_right hge, List.getD, List.getElem?_eq_none hge]

/-! ### Descriptor banks -/

/-- Descriptors keyed by tag words. -/
abbrev Bank := List (List Bool × QueryData)

abbrev bankEnc : Bank ↪ List Bool := encList (encProd encBits queryEncoding)

/-- The descriptor read for an unknown tag. -/
def nullQuery : QueryData := ((0, 0), ([], []))

/-- The tag part of an address word (no session bits in the format session). -/
def tagKey (w : List Bool) : List Bool := w.take (BitCode.tagWidth 12)

/-- The descriptor selected by the tag of `p.2`. -/
def bankQuery (p : Bank × List Bool) : QueryData := (p.1.lookup (tagKey p.2)).getD nullQuery

/-- **The seeded cell word**: evaluate the selected descriptor at the input part, pad to the
answer width stored in the descriptor. -/
def seedWord (p : Bank × List Bool) : List Bool :=
  padWord (bankQuery p).1.2
    (queryEval (bankQuery p, (p.2.drop (BitCode.tagWidth 12)).take (bankQuery p).1.1))

theorem seedWord_ppt : ComputableInPolyTime seedWord (encProd bankEnc encBits) encBits := by
  have hb := fst bankEnc encBits
  have hw := snd bankEnc encBits
  have hk : ComputableInPolyTime (fun p : Bank × List Bool => tagKey p.2)
      (encProd bankEnc encBits) encBits := bitsTakeWithInput hw (const _)
  have hq : ComputableInPolyTime bankQuery (encProd bankEnc encBits) queryEncoding :=
    optionGetDWithInput (listLookup_with hb hk) (const nullQuery)
  have hin := hq.fst'.fst'
  have hout := hq.fst'.snd'
  have hx := bitsTakeWithInput (bitsDropWithInput hw (const (BitCode.tagWidth 12))) hin
  have he := polyTime_queryEval.comp (hq.prod hx)
  exact bitsTakeWithInput (bitsAppend he ((bitsReplicate false).comp hout)) hout

/-- The twelve purposes, in tag order. -/
def purposes : List Purpose :=
  [.matrix, .shared, .inner, .outer, .pad, .check, .tweak, .tag, .output, .first, .bind,
    .challenge]

theorem mem_purposes (d : Purpose) : d ∈ purposes := by cases d <;> simp [purposes]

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

/-- The bank of a family of descriptors. -/
def bankOf (q : Purpose → QueryData) : Bank :=
  purposes.map fun d => (tagWord (purposeIndex d), q d)

theorem lookup_map_injective {ι β : Type} {g : ι → List Bool} (hg : Function.Injective g)
    (q : ι → β) : ∀ (l : List ι) (d : ι), d ∈ l →
      (l.map fun e => (g e, q e)).lookup (g d) = some (q d)
  | [], _, h => absurd h List.not_mem_nil
  | e :: l, d, h => by
    by_cases he : d = e
    · subst he
      simp
    · have hne : (g d == g e) = false := beq_eq_false_iff_ne.mpr fun h' => he (hg h')
      simp only [List.map_cons, List.lookup, hne]
      exact lookup_map_injective hg q l d ((List.mem_cons.mp h).resolve_left he)

theorem lookup_bankOf (q : Purpose → QueryData) (d : Purpose) :
    (bankOf q).lookup (tagWord (purposeIndex d)) = some (q d) :=
  lookup_map_injective tagWord_injective q purposes d (mem_purposes d)

/-! ### The seeded local table -/

/-- The descriptor of purpose `d` of a local seed (`polyHashes_eval`). -/
def localQuery (k m : ℕ) (c : Seed (polyHashes k) m) (d : Purpose) : QueryData :=
  addressQuery (fieldWidth_ne k d) (inputCode k d).width (answerCode k d).width (c d ())

variable {Sid : Type} [Global.Session Sid]

variable (Sid) in
/-- The descriptor of purpose `d` of a foreign seed (`polyForeign_eval`). -/
def foreignQuery (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) (d : Purpose) : QueryData :=
  addressQuery (foreignWidth_ne (Sid := Sid) k d)
    (Global.Session.wire (Sid := Sid).width + (inputCode k d).width) (answerCode k d).width (c d ())

theorem word_reply (k : ℕ) (d : Purpose) (b : Fin (answerCode k d).width → Bool) :
    word (answerCode k d) ((coords k d).reply b) = List.ofFn b := by
  show List.ofFn ((answerCode k d).enc ((coords k d).reply b)) = _
  congr 1
  exact Equiv.ofBijective_apply_symm_apply _ _ b

theorem tagKey_fetch (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    tagKey (fetchWord k ⟨d, x⟩) = tagWord (purposeIndex d) := by
  rw [fetchWord_eq, tagKey, List.append_assoc, List.take_left' (length_tagWord _)]

theorem input_fetch (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    ((fetchWord k ⟨d, x⟩).drop (BitCode.tagWidth 12)).take (inputCode k d).width =
      word (inputCode k d) x := by
  rw [fetchWord_eq, List.append_assoc, List.drop_left' (length_tagWord _)]
  exact List.take_left' List.length_ofFn

/-- **The seeded cell word on a fetch word** is the value word of the seeded local table. -/
theorem seedWord_local (k m : ℕ) (c : Seed (polyHashes k) m) (x : (shape k).Address) :
    seedWord (bankOf (localQuery k m c), fetchWord k x) =
      valueWord k x (Seeded.table (polyHashes k) c x) := by
  obtain ⟨d, x⟩ := x
  have hq : bankQuery (bankOf (localQuery k m c), fetchWord k ⟨d, x⟩) = localQuery k m c d := by
    rw [bankQuery, tagKey_fetch, lookup_bankOf, Option.getD_some]
  rw [seedWord, hq]
  change padWord (answerCode k d).width (queryEval (localQuery k m c d,
    ((fetchWord k ⟨d, x⟩).drop (BitCode.tagWidth 12)).take (inputCode k d).width)) = _
  rw [input_fetch, valueWord, Seeded.table_apply, polyHashes_eval, word_reply, padWord_eq]
  rfl

/-! ### Overlays as word pairs -/

/-- Word pairs of typed overlay entries. -/
abbrev Pairs := List (List Bool × List Bool)

abbrev pairsEnc : Pairs ↪ List Bool := encList (encProd encBits encBits)

/-- The word pair of an entry: its fetch word and its value word. -/
def entryPair (k : ℕ) (e : Σ x : (shape k).Address, (shape k).Value x) : List Bool × List Bool :=
  (fetchWord k e.1, valueWord k e.1 e.2)

theorem fetchWord_injective (k : ℕ) : Function.Injective (fetchWord k) := fun _ _ h =>
  congrArg Prod.snd ((word (@encoding Unit formatSession k).address).injective h)

theorem entryPair_injective (k : ℕ) : Function.Injective (entryPair k) := by
  rintro ⟨x, v⟩ ⟨y, u⟩ h
  obtain ⟨hx, hv⟩ := Prod.mk.inj h
  obtain rfl := fetchWord_injective k hx
  obtain rfl := (word (answerCode k x.1)).injective hv
  rfl

/-- **First-match lookup of the word pairs is `dlookup` of the typed entries.** -/
theorem lookup_pairs (k : ℕ) (L : List (Σ x : (shape k).Address, (shape k).Value x))
    (x : (shape k).Address) :
    (L.map (entryPair k)).lookup (fetchWord k x) = (L.dlookup x).map (valueWord k x) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨y, v⟩ := e
    by_cases h : x = y
    · subst h
      simp [entryPair, List.dlookup_cons_eq]
    · have hne : (fetchWord k x == fetchWord k y) = false :=
        beq_eq_false_iff_ne.mpr fun h' => h (fetchWord_injective k h')
      simp only [List.map_cons, entryPair, List.lookup, hne]
      rw [List.dlookup_cons_ne _ _ h]
      exact ih

/-! ### Injectivity of the descriptors in the seed -/

theorem addressQuery_injective {w m : ℕ} (hw : w ≠ 0) (a b : ℕ) :
    Function.Injective (fun c : Fin m → BinaryField w => addressQuery hw a b c) := by
  intro c c' h
  have h2 := congrArg (fun q : QueryData => q.2.2) h
  simp only [addressQuery, QromOT.BatchOT.CertifiedHash.seededQuery, List.reverse_inj] at h2
  funext i
  have hi := congrFun (List.ofFn_injective h2) i
  exact (BinaryField.equivBits hw).injective (List.ofFn_injective hi)

end TableWords

end QromOT.BatchOT.Grouped.Lattice.Certified
