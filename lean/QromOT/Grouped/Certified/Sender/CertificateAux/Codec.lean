import QromOT.Grouped.Certified.Sender.Machine

/-! # X4m2 (codec): the state words of the uniform sender machine

The state `SenderState Sid k` of X4m1's machine is written as three words,

  `stateEnc k st = encProd (staticEnc k (toStatic st), encProd (cacheWord k st.cache, memory word))`:

* the **static word** `staticEnc k s` of the boot data `s = toStatic st` (audit 4, fix (b)):
  the two stored bank words (`bankEncoding`, modulus words included, never validated), then the
  patch as framed entry words `setupEntry k e` (as the cache stores its cells);
* the **cache word** `encList (cellEnc k) cache`: every programmed cell `⟨(t, x), v⟩` as the
  pair `(word Session.wire t, setupEntry k ⟨x, v⟩)` (`cell`): the session word and the entry word
  the caller wrote (so a programming batch is stored as written);
* the **memory word** `word (memoryCodeX2.code k) st.memory`.

Decoding is componentwise (`stateDecode`): the static word by re-parsing (`staticDecode`: the
two banks by `bankRead`, normalized by `normBanks` to the fixed default banks when their tags,
widths or word lengths are wrong; the valid entry frames of the patch, `Wire.writesDecode`; no
modulus is ever computed), the cache word frame by frame (`cellRead`: session word before the
first delimiter, entry word after; other frames dropped), the memory word by `readWord`. Hence
normalization is componentwise too (`stateEnc_decode`, `cacheDecode_norm`).

With this layout the two projections the gate and the network program read are word maps, given
a conversion `pair` of entry words into X4o's word pairs (`pair (k, setupEntry k e) = entryPair k e`):

* `view_data`: the word data of the table view `st.view sid` is `k`, the stored banks, the
  converted patch entry words and the pairs of the local cells (`localPairs`, a filter of the
  cells);
* `rows_eq`: the foreign rows `st.rows` are the cells re-addressed and padded (`rowOf`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode partialInv_some inCode_eq_isSome)
open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The static part -/

variable (Sid) in
/-- **The boot data of a state** (never changed by an activation): the two stored banks, well
formed at `k`, and the boot patch. Audit 4, fix (b): `Bank × Bank × patch`, with the
well-formedness proof of the banks. -/
structure Static (k : ℕ) where
  /-- The stored local bank. -/
  loc : Bank
  /-- The stored foreign bank. -/
  «for» : Bank
  /-- The stored banks are well formed. -/
  wf : WellFormed Sid k loc «for» = true
  /-- The boot patch. -/
  patch : List (Σ x : (shape k).Address, (shape k).Value x)

/-- The word data of boot data: the two banks and the patch entries as entry words. -/
abbrev StaticData := Bank × Bank × List (List Bool)

abbrev staticDataEnc : StaticData ↪ List Bool :=
  encProd bankEncoding (encProd bankEncoding (encList encBits))

/-- The word data of boot data. -/
def Static.data {k : ℕ} (s : Static Sid k) : StaticData :=
  (s.loc, s.for, s.patch.map (setupEntry k))

theorem Static.data_injective (k : ℕ) : Function.Injective (Static.data (Sid := Sid) (k := k)) := by
  rintro ⟨l, f, _, P⟩ ⟨l₂, f₂, _, P₂⟩ h
  simp only [Static.data, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hP⟩ := h
  obtain rfl := List.map_injective_iff.mpr (setupEntry k).injective hP
  rfl

variable (Sid) in
/-- **The static word**: the two bank words, then the patch as framed entry words. -/
def staticEnc (k : ℕ) : Static Sid k ↪ List Bool :=
  ⟨fun s => staticDataEnc s.data, staticDataEnc.injective.comp (Static.data_injective k)⟩

theorem staticEnc_apply (k : ℕ) (s : Static Sid k) :
    staticEnc Sid k s = staticDataEnc (s.loc, s.for, s.patch.map (setupEntry k)) := rfl

variable (Sid) in
/-- The banks read off a static word, normalized (`normBanks`: the default banks if they are
not well formed). -/
def staticBanks (k : ℕ) (w : List Bool) : Bank × Bank :=
  normBanks Sid k (bankRead (undelimit w), bankRead (undelimit (dropDelimited w)))

variable (Sid) in
/-- **Decoding the static word**: re-parse the two banks (normalized to well-formed banks) and the
valid entry frames of the patch. Total. -/
def staticDecode (k : ℕ) (w : List Bool) : Static Sid k :=
  ⟨(staticBanks Sid k w).1, (staticBanks Sid k w).2, wellFormed_normBanks k _,
    Wire.writesDecode (setupEntry k) (dropDelimited (dropDelimited w))⟩

theorem encList_map_setupEntry (k : ℕ) (l : List (Wire.Entry k)) :
    encList encBits (l.map (setupEntry k)) = encList (setupEntry k) l :=
  (encList_eq_encList_bits_map _ _).symm

@[simp] theorem staticDecode_enc (k : ℕ) (s : Static Sid k) :
    staticDecode Sid k (staticEnc Sid k s) = s := by
  obtain ⟨l, f, hw, P⟩ := s
  have hb : staticBanks Sid k (staticEnc Sid k ⟨l, f, hw, P⟩) = (l, f) := by
    simp only [staticBanks, staticEnc_apply, Cslib.Encoding.encProd_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, bankRead_enc]
    exact normBanks_of hw
  unfold staticDecode
  simp only [hb]
  simp only [staticEnc_apply, Cslib.Encoding.encProd_apply, dropDelimited_delimit_append,
    encList_map_setupEntry, Wire.writesDecode_enc]

/-! ### The cache cells -/

/-- The word data of a cell: session word, entry word. -/
abbrev Cell := List Bool × List Bool

/-- Their encoding. -/
abbrev cellPairEnc : Cell ↪ List Bool := encProd encBits encBits

variable (Sid) in
/-- **The word data of a cache cell** `⟨(t, x), v⟩`: the session word of `t` and the programmed
entry word `setupEntry k ⟨x, v⟩` (the word the caller wrote). -/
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
def toStatic {k : ℕ} (st : SenderState Sid k) : Static Sid k :=
  ⟨st.loc, st.for, st.wf, st.patch⟩

/-- A state from boot data, cache and memory. -/
def ofParts {k : ℕ} (s : Static Sid k) (c : CacheList (shape k) Sid) (m : (shape k).Memory) :
    SenderState Sid k :=
  ⟨s.loc, s.for, s.wf, s.patch, c, m⟩

theorem ofParts_static {k : ℕ} (st : SenderState Sid k) :
    ofParts (toStatic st) st.cache st.memory = st := rfl

/-- The three words of a state. -/
abbrev Words := List Bool × List Bool × List Bool

/-- Their encoding. -/
abbrev wordsEnc : Words ↪ List Bool := encProd encBits (encProd encBits encBits)

variable (Sid) in
/-- **The three words of a state**: static, cache, memory. -/
def stateWords (k : ℕ) (st : SenderState Sid k) : Words :=
  (staticEnc Sid k (toStatic st), encList (cellEnc Sid k) st.cache,
    word (memoryCodeX2.code k) st.memory)

theorem stateWords_injective (k : ℕ) : Function.Injective (stateWords Sid k) := by
  rintro ⟨l, f, w, P, C, M⟩ ⟨l₂, f₂, w₂, P₂, C₂, M₂⟩ h
  obtain ⟨hs, h⟩ := Prod.mk.inj h
  obtain ⟨hc, hm⟩ := Prod.mk.inj h
  have hs' := (staticEnc Sid k).injective hs
  simp only [toStatic, Static.mk.injEq] at hs'
  obtain ⟨rfl, rfl, rfl⟩ := hs'
  obtain rfl := (encList (cellEnc Sid k)).injective hc
  obtain rfl := (word (memoryCodeX2.code k)).injective hm
  rfl

variable (Sid) in
/-- **The state word.** -/
def stateEnc (k : ℕ) : SenderState Sid k ↪ List Bool :=
  ⟨fun st => wordsEnc (stateWords Sid k st), wordsEnc.injective.comp (stateWords_injective k)⟩

theorem stateEnc_apply (k : ℕ) (st : SenderState Sid k) :
    stateEnc Sid k st = wordsEnc (stateWords Sid k st) := rfl

variable (Sid) in
/-- **Decoding a state word**, componentwise. -/
def stateDecode (k : ℕ) (w : List Bool) : SenderState Sid k :=
  ofParts (staticDecode Sid k (undelimit w)) (cacheDecode Sid k (undelimit (dropDelimited w)))
    (readWord (memoryCodeX2.code k) (memoryCodeX2.dflt k) (dropDelimited (dropDelimited w)))

theorem stateDecode_enc (k : ℕ) (st : SenderState Sid k) :
    stateDecode Sid k (stateEnc Sid k st) = st := by
  simp only [stateDecode, stateEnc_apply, stateWords, wordsEnc, Cslib.Encoding.encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, staticDecode_enc,
    cacheDecode_enc, readWord_word]
  rfl

variable (Sid) in
/-- **The state codec** of the certificate. -/
def senderCodec (k : ℕ) : WordCodec (SenderState Sid k) :=
  ⟨stateEnc Sid k, stateDecode Sid k, stateDecode_enc k⟩

variable (Sid) in
/-- The normalized static word. -/
def staticNorm (k : ℕ) (w : List Bool) : List Bool := staticEnc Sid k (staticDecode Sid k w)

/-- **Normalization is componentwise.** -/
theorem stateEnc_decode (k : ℕ) (w : List Bool) :
    stateEnc Sid k (stateDecode Sid k w) =
      wordsEnc (staticNorm Sid k (undelimit w),
        cacheNorm Sid k (undelimit (dropDelimited w)),
        word (memoryCodeX2.code k)
          (readWord (memoryCodeX2.code k) (memoryCodeX2.dflt k) (dropDelimited (dropDelimited w)))) := by
  rw [stateEnc_apply, stateDecode, ← cacheDecode_norm]
  rfl

/-! ### The table view and the rows -/

section Pair
variable (pair : ℕ × List Bool → List Bool × List Bool)

/-- The word pairs of the local cells: the cells of session word `sw`, their entry words
converted by `pair`. -/
def localPairs (k : ℕ) (sw : List Bool) (l : List Cell) : TableWords.Pairs :=
  (l.filter fun t => t.1 == sw).map fun t => pair (k, t.2)

variable {pair} (hpe : ∀ k (e : Wire.Entry k), pair (k, setupEntry k e) = TableWords.entryPair k e)
include hpe

theorem localPairs_cells [DecidableEq Sid] (k : ℕ) (sid : Sid) (c : CacheList (shape k) Sid) :
    localPairs pair k (word Global.Session.wire sid) (c.map (cell Sid k)) =
      (localEntries sid c).map (TableWords.entryPair k) := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    obtain ⟨⟨t, x⟩, v⟩ := e
    by_cases h : t = sid
    · subst h
      simp only [localPairs, List.map_cons, List.filter_cons, cell, beq_self_eq_true,
        localEntries, List.filterMap_cons, ↓reduceIte] at ih ⊢
      rw [hpe]
      exact congrArg _ ih
    · have hne : (word Global.Session.wire t == word Global.Session.wire sid) = false :=
        beq_eq_false_iff_ne.mpr fun h' => h ((word Global.Session.wire).injective h')
      simp only [localPairs, List.map_cons, List.filter_cons, cell, hne, localEntries,
        List.filterMap_cons, h, ↓reduceIte] at ih ⊢
      exact ih

/-- **The word data of the table view**: unary `k`, the stored banks, the patch entry words and
the local pairs, converted by `pair`. -/
theorem view_data [DecidableEq Sid] (k : ℕ) (sid : Sid) (st : SenderState Sid k) :
    TableView.data (st.view sid) =
      (k, st.loc, st.for, (st.patch.map (setupEntry k)).map fun e => pair (k, e),
        localPairs pair k (word Global.Session.wire sid) (st.cache.map (cell Sid k))) := by
  rw [localPairs_cells hpe, List.map_map]
  simp only [TableView.data, SenderState.view]
  congr 4
  exact List.map_congr_left fun e _ => (hpe k e).symm

/-- **The foreign rows of a state** are its cells, re-addressed and padded. -/
theorem rows_eq (k : ℕ) (st : SenderState Sid k) :
    st.rows = (st.cache.map (cell Sid k)).map fun t => rowOf t.1 (answerSize k) (pair (k, t.2)) := by
  rw [SenderState.rows, foreignRows, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨⟨t, x⟩, v⟩ := e
  change _ = rowOf _ _ (pair (k, setupEntry k ⟨x, v⟩))
  rw [hpe]
  exact entryRow_pair k t ⟨x, v⟩

end Pair

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
