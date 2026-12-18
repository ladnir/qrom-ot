import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Live
import QromOT.Efficiency.Sampling.Parser

/-! # X5m2 (codec): the state words of the uniform honest-slot machine

The state `HonestState Sid k` of X5m1's machine is written as three words,

  `stateEnc k st = encProd (staticEnc k (toStatic st), encProd (cacheWord k st.cache, live word))`:

* the **static word** `staticEnc Sid k s` of the boot data `s = toStatic st : Static Sid k`
  (`Bank × Bank × patch` with the banks well formed, `WellFormed Sid k`): the two stored banks as
  plain bank words (`bankEncoding`) and the patch as its entry words (`setupEntry`, like the
  cache). Decoding **reparses** (`staticDecode`): the banks with the total parser `Gate.bankRead`
  (frames, `queryOfBits`), normalized by `Gate.normBanks` (the default banks `defaultLoc`,
  `defaultFor`, zero modulus words, unless well formed; as on the sender side), the patch as the
  valid entry frames. No modulus value is validated or produced (`staticNorm_eq`; audit 4,
  fix (b));
* the **cache word** `encList (cellEnc k) cache`: every programmed cell `⟨(t, x), v⟩` as the
  pair `(word Session.wire t, setupEntry k ⟨x, v⟩)` (`cell`);
* the **live word** `word (liveCode k) (toLive st)`: coins, clock, lazy cache (`Live.lean`).

The static and cache parts follow the sender certificate (X4m2) verbatim. Decoding is
componentwise (`stateDecode`), so normalization is componentwise too (`stateEnc_decode`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode partialInv_some inCode_eq_isSome)
open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open QromOT.BatchOT.CertifiedHash (queryEncoding queryOfBits queryOfBits_eq)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### Patch words -/

/-- **The patch read off a patch word**: its valid entry frames (`SetupWords.writesDecode`). -/
abbrev patchDecode (k : ℕ) (w : List Bool) : List (Σ x : (shape k).Address, (shape k).Value x) :=
  SetupWords.writesDecode setupEntry k w

/-- The entry words of a decoded patch are its valid frames. -/
theorem patchDecode_entries (k : ℕ) (v : List Bool) :
    (patchDecode k v).map (setupEntry k) = (frames v).filter (inCode (setupEntry k)) := by
  unfold patchDecode SetupWords.writesDecode
  induction frames v with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    cases h : Function.partialInv (setupEntry k) a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some (setupEntry k) a x h]

/-- **The normalized patch word**: the valid entry frames, re-framed. -/
theorem patchDecode_norm (k : ℕ) (v : List Bool) :
    encList (setupEntry k) (patchDecode k v) =
      encList encBits ((frames v).filter (inCode (setupEntry k))) := by
  rw [encList_eq_encList_bits_map, patchDecode_entries]

/-! ### The static part -/

/-- The words of boot data: two banks and a patch. -/
abbrev StaticData (k : ℕ) : Type :=
  Bank × Bank × List (Σ x : (shape k).Address, (shape k).Value x)

variable (Sid) in
/-- **The boot data of a state**: the two stored banks, well formed at `k` (`WellFormed`), and
the patch (never changed by an activation). -/
abbrev Static (k : ℕ) : Type := {s : StaticData k // WellFormed Sid k s.1 s.2.1 = true}

/-- The table view of boot data, with an empty cache. -/
def Static.view {k : ℕ} (s : Static Sid k) : TableView Sid := ⟨k, s.1.1, s.1.2.1, s.1.2.2, []⟩

/-- The words of boot data: both banks as bank words, then the patch as entry words. -/
abbrev staticDataEnc (k : ℕ) : StaticData k ↪ List Bool :=
  encProd bankEncoding (encProd bankEncoding (encList (setupEntry k)))

variable (Sid) in
/-- **The static word**: both stored banks as bank words, then the patch as entry words. -/
def staticEnc (k : ℕ) : Static Sid k ↪ List Bool :=
  ⟨fun s => staticDataEnc k s.1, (staticDataEnc k).injective.comp Subtype.val_injective⟩

theorem staticEnc_apply (k : ℕ) (s : Static Sid k) : staticEnc Sid k s = staticDataEnc k s.1 :=
  rfl

variable (Sid) in
/-- **The banks read off a static word**: reparsed (`bankRead`, total) and normalized
(`normBanks`: the default banks unless well formed; as on the sender side). -/
def staticBanks (k : ℕ) (w : List Bool) : Bank × Bank :=
  normBanks Sid k (bankRead (undelimit w), bankRead (undelimit (dropDelimited w)))

variable (Sid) in
/-- **Decoding the static word**: the normalized reparsed banks, the patch by its valid entry
frames. -/
def staticDecode (k : ℕ) (w : List Bool) : Static Sid k :=
  ⟨((staticBanks Sid k w).1, (staticBanks Sid k w).2,
    patchDecode k (dropDelimited (dropDelimited w))), wellFormed_normBanks k _⟩

@[simp] theorem staticDecode_enc (k : ℕ) (s : Static Sid k) :
    staticDecode Sid k (staticEnc Sid k s) = s := by
  obtain ⟨⟨l, f, P⟩, hw⟩ := s
  have hb : staticBanks Sid k (staticEnc Sid k ⟨(l, f, P), hw⟩) = (l, f) := by
    simp only [staticBanks, staticEnc_apply, Cslib.Encoding.encProd_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, bankRead_enc]
    exact normBanks_of hw
  apply Subtype.ext
  simp only [staticDecode, hb]
  simp only [staticEnc_apply, Cslib.Encoding.encProd_apply,
    dropDelimited_delimit_append, patchDecode, SetupWords.writesDecode_enc]

variable (Sid) in
/-- The normalized static word. -/
def staticNorm (k : ℕ) (w : List Bool) : List Bool :=
  staticEnc Sid k (staticDecode Sid k w)

/-- **Normalizing a static word**: the normalized reparsed banks, then the valid entry frames of
the patch part, re-framed. -/
theorem staticNorm_eq (k : ℕ) (w : List Bool) :
    staticNorm Sid k w = encProd encBits (encProd encBits encBits)
      (bankEncoding (staticBanks Sid k w).1,
        (bankEncoding (staticBanks Sid k w).2,
          encList encBits ((frames (dropDelimited (dropDelimited w))).filter
            (inCode (setupEntry k))))) := by
  rw [staticNorm, staticEnc_apply, staticDecode, Cslib.Encoding.encProd_apply,
    Cslib.Encoding.encProd_apply, Cslib.Encoding.encProd_apply, Cslib.Encoding.encProd_apply,
    patchDecode_norm]
  rfl

/-! ### The cache cells -/

/-- The word data of a cell: session word, entry word. -/
abbrev Cell := List Bool × List Bool

/-- Their encoding. -/
abbrev cellPairEnc : Cell ↪ List Bool := encProd encBits encBits

variable (Sid) in
/-- **The word data of a cache cell** `⟨(t, x), v⟩`: the session word of `t` and the programmed
entry word `setupEntry k ⟨x, v⟩`. -/
def cell (k : ℕ) (e : ForeignEntry Sid k) : Cell :=
  (word Global.Session.wire e.1.1, setupEntry k ⟨e.1.2, e.2⟩)

theorem cell_injective (k : ℕ) : Function.Injective (cell Sid k) := by
  rintro ⟨⟨t, x⟩, v⟩ ⟨⟨t₂, x₂⟩, v₂⟩ h
  obtain ⟨ht, hp⟩ := Prod.mk.inj h
  obtain rfl := (word Global.Session.wire).injective ht
  have he := (setupEntry k).injective hp
  simp only [Sigma.mk.injEq] at he
  obtain ⟨rfl, hv⟩ := he
  obtain rfl := eq_of_heq hv
  rfl

variable (Sid) in
/-- **The word of a cache cell.** -/
def cellEnc (k : ℕ) : ForeignEntry Sid k ↪ List Bool :=
  ⟨fun e => cellPairEnc (cell Sid k e), cellPairEnc.injective.comp (cell_injective k)⟩

theorem cellEnc_apply (k : ℕ) (e : ForeignEntry Sid k) :
    cellEnc Sid k e = delimit (word Global.Session.wire e.1.1) ++ setupEntry k ⟨e.1.2, e.2⟩ := rfl

variable (Sid) in
/-- Reading one frame as a cell: session word before the first delimiter, entry word after. -/
def cellRead (k : ℕ) (f : List Bool) : Option (ForeignEntry Sid k) :=
  match Function.partialInv (word Global.Session.wire) (undelimit f),
    Function.partialInv (setupEntry k) (dropDelimited f) with
  | some t, some e => some ⟨(t, e.1), e.2⟩
  | _, _ => none

variable (Sid) in
/-- The validity of a frame as a cell. -/
def cellValid (k : ℕ) (f : List Bool) : Bool :=
  inCode (word (Global.Session.wire (Sid := Sid))) (undelimit f) && inCode (setupEntry k) (dropDelimited f)

/-- The cell word read off a valid frame. -/
def cellNorm (f : List Bool) : List Bool := delimit (undelimit f) ++ dropDelimited f

theorem cellRead_enc (k : ℕ) (e : ForeignEntry Sid k) : cellRead Sid k (cellEnc Sid k e) = some e := by
  rw [cellRead, cellEnc_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    Function.partialInv_left (word Global.Session.wire).injective,
    Function.partialInv_left (setupEntry k).injective]

theorem cellRead_spec (k : ℕ) (f : List Bool) :
    (cellRead Sid k f).map (cellEnc Sid k) = if cellValid Sid k f then some (cellNorm f) else none := by
  unfold cellRead cellValid
  rw [inCode_eq_isSome, inCode_eq_isSome]
  cases h₁ : Function.partialInv (word (Global.Session.wire (Sid := Sid))) (undelimit f) with
  | none => simp
  | some t =>
    cases h₂ : Function.partialInv (setupEntry k) (dropDelimited f) with
    | none => simp
    | some e =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [cellEnc_apply, cellNorm, partialInv_some _ _ t h₁]
      exact congrArg _ (partialInv_some _ _ e h₂)

variable (Sid) in
/-- Decoding a cache word frame by frame; frames that are not cells are dropped. -/
def cacheDecode (k : ℕ) (w : List Bool) : CacheList (shape k) Sid :=
  (frames w).filterMap (cellRead Sid k)

@[simp] theorem cacheDecode_enc (k : ℕ) (c : CacheList (shape k) Sid) :
    cacheDecode Sid k (encList (cellEnc Sid k) c) = c := by
  rw [cacheDecode, frames_encList]
  induction c with
  | nil => rfl
  | cons x xs ih => simp [ih, cellRead_enc]

variable (Sid) in
/-- The normalized cache word: the valid frames, as cell words. -/
def cacheNorm (k : ℕ) (w : List Bool) : List Bool :=
  encList encBits (((frames w).filter (cellValid Sid k)).map cellNorm)

/-- **The cache word of a decoded word** keeps the frames that are cells. -/
theorem cacheDecode_norm (k : ℕ) (w : List Bool) :
    encList (cellEnc Sid k) (cacheDecode Sid k w) = cacheNorm Sid k w := by
  unfold cacheDecode cacheNorm
  rw [encList_eq_encList_bits_map (cellEnc Sid k)]
  apply congrArg (fun l : List (List Bool) => encList encBits l)
  induction frames w with
  | nil => rfl
  | cons a xs ih =>
    have h := cellRead_spec (Sid := Sid) k a
    rw [List.filter_cons, List.filterMap_cons]
    cases hr : cellRead Sid k a with
    | none =>
      rw [hr, Option.map_none] at h
      have hv : cellValid Sid k a = false := by
        cases hv : cellValid Sid k a
        · rfl
        · rw [hv] at h; simp at h
      simpa [hv] using ih
    | some x =>
      rw [hr, Option.map_some] at h
      have hv : cellValid Sid k a = true := by
        cases hv : cellValid Sid k a
        · rw [hv] at h; simp at h
        · rfl
      rw [hv] at h
      simp only [hv, ↓reduceIte, List.map_cons, Option.some.injEq] at h ⊢
      rw [ih, h]

/-! ### The state -/

/-- The boot data of a state. -/
def toStatic {k : ℕ} (st : HonestState Sid k) : Static Sid k :=
  ⟨(st.loc, st.for, st.patch), st.wf⟩

/-- The live data of a state. -/
def toLive {k : ℕ} (st : HonestState Sid k) : Live k :=
  (st.sender, st.first, st.receiver, st.clock, st.lazy)

/-- A state from boot data, cache and live data. -/
def ofParts {k : ℕ} (s : Static Sid k) (c : CacheList (shape k) Sid) (l : Live k) :
    HonestState Sid k :=
  ⟨s.1.1, s.1.2.1, s.2, s.1.2.2, c, l.1, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2⟩

theorem ofParts_parts {k : ℕ} (st : HonestState Sid k) :
    ofParts (toStatic st) st.cache (toLive st) = st := rfl

/-- **The read view of a state is the view of its boot data.** -/
theorem readView_static {k : ℕ} (st : HonestState Sid k) : st.readView = (toStatic st).view := rfl

/-- The three words of a state. -/
abbrev Words := List Bool × List Bool × List Bool

/-- Their encoding. -/
abbrev wordsEnc : Words ↪ List Bool := encProd encBits (encProd encBits encBits)

variable (Sid) in
/-- **The three words of a state**: static, cache, live. -/
def stateWords (k : ℕ) (st : HonestState Sid k) : Words :=
  (staticEnc Sid k (toStatic st), encList (cellEnc Sid k) st.cache, word (liveCode k) (toLive st))

theorem stateWords_injective (k : ℕ) : Function.Injective (stateWords Sid k) := by
  intro st st₂ h
  obtain ⟨hs, h⟩ := Prod.mk.inj h
  obtain ⟨hc, hl⟩ := Prod.mk.inj h
  have hs' := (staticEnc Sid k).injective hs
  have hc' := (encList (cellEnc Sid k)).injective hc
  have hl' := (word (liveCode k)).injective hl
  rw [← ofParts_parts st, ← ofParts_parts st₂, hs', hc', hl']

variable (Sid) in
/-- **The state word.** -/
def stateEnc (k : ℕ) : HonestState Sid k ↪ List Bool :=
  ⟨fun st => wordsEnc (stateWords Sid k st), wordsEnc.injective.comp (stateWords_injective k)⟩

theorem stateEnc_apply (k : ℕ) (st : HonestState Sid k) :
    stateEnc Sid k st = wordsEnc (stateWords Sid k st) := rfl

/-- The static part of a state word. -/
abbrev staticPart (w : List Bool) : List Bool := undelimit w

/-- The cache part of a state word. -/
abbrev cachePart (w : List Bool) : List Bool := undelimit (dropDelimited w)

/-- The live part of a state word. -/
abbrev livePart (w : List Bool) : List Bool := dropDelimited (dropDelimited w)

/-- The live data decoded from a live word. -/
def liveDecode (k : ℕ) (w : List Bool) : Live k := readWord (liveCode k) (liveDefault.val k) w

variable (Sid) in
/-- **Decoding a state word**, componentwise. -/
def stateDecode (k : ℕ) (w : List Bool) : HonestState Sid k :=
  ofParts (staticDecode Sid k (staticPart w)) (cacheDecode Sid k (cachePart w))
    (liveDecode k (livePart w))

theorem parts_stateEnc (k : ℕ) (st : HonestState Sid k) :
    staticPart (stateEnc Sid k st) = staticEnc Sid k (toStatic st) ∧
      cachePart (stateEnc Sid k st) = encList (cellEnc Sid k) st.cache ∧
      livePart (stateEnc Sid k st) = word (liveCode k) (toLive st) := by
  simp only [staticPart, cachePart, livePart, stateEnc_apply, stateWords, wordsEnc,
    Cslib.Encoding.encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, and_self]

theorem stateDecode_enc (k : ℕ) (st : HonestState Sid k) :
    stateDecode Sid k (stateEnc Sid k st) = st := by
  obtain ⟨h₁, h₂, h₃⟩ := parts_stateEnc k st
  rw [stateDecode, h₁, h₂, h₃, staticDecode_enc, cacheDecode_enc, liveDecode, readWord_word]
  rfl

variable (Sid) in
/-- **The state codec** of the certificate. -/
def honestCodec (k : ℕ) : WordCodec (HonestState Sid k) :=
  ⟨stateEnc Sid k, stateDecode Sid k, stateDecode_enc k⟩

/-- **Normalization is componentwise.** -/
theorem stateEnc_decode (k : ℕ) (w : List Bool) :
    stateEnc Sid k (stateDecode Sid k w) =
      wordsEnc (staticNorm Sid k (staticPart w), cacheNorm Sid k (cachePart w),
        word (liveCode k) (liveDecode k (livePart w))) := by
  rw [stateEnc_apply, stateDecode, ← cacheDecode_norm]
  rfl

/-- The decoded live data of a state word. -/
theorem toLive_stateDecode (k : ℕ) (w : List Bool) :
    toLive (stateDecode Sid k w) = liveDecode k (livePart w) := rfl

/-- The decoded boot data of a state word. -/
theorem toStatic_stateDecode (k : ℕ) (w : List Bool) :
    toStatic (stateDecode Sid k w) = staticDecode Sid k (staticPart w) := rfl

/-- **The length of a state word** is the sum of its parts, plus the two delimiters. -/
theorem length_stateEnc (k : ℕ) (st : HonestState Sid k) :
    (stateEnc Sid k st).length =
      2 * (staticEnc Sid k (toStatic st)).length + 1 +
        (2 * (encList (cellEnc Sid k) st.cache).length + 1 + (liveCode k).width) := by
  simp only [stateEnc_apply, stateWords, wordsEnc, Cslib.Encoding.length_encProd, encBits_apply,
    QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
