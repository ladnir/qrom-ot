import QromOT.Grouped.Certified.Sender.Machine

/-! # X4m2 (codec): the state words of the uniform sender machine

The state `SenderState Sid k` of X4m1's machine is written as three words,

  `stateEnc k st = encProd (staticEnc k (toStatic st), encProd (cacheWord k st.cache, memory word))`:

* the **static word** `staticEnc k s`: the index word `TableView.enc` of the table view of the
  boot data `s = (toStatic st)` (degrees, seeds, patch) with an empty cache;
* the **cache word** `encList (cellEnc k) cache`: every programmed cell `⟨(t, x), v⟩` as the
  pair `(word Session.wire t, setupEntry k ⟨x, v⟩)` (`cell`): the session word and the entry word
  the caller wrote (so a programming batch is stored as written);
* the **memory word** `word (memoryCodeX2.code k) st.memory`.

Decoding is componentwise (`stateDecode`): the static word by the partial inverse of `staticEnc`
(default `staticDefault`), the cache word frame by frame (`cellRead`: session word before the
first delimiter, entry word after; other frames dropped), the memory word by `readWord`. Hence
normalization is componentwise too (`stateEnc_decode`, `cacheDecode_norm`).

With this layout the two projections the gate and the network program read are word maps, given
a conversion `pair` of entry words into X4o's word pairs (`pair (k, setupEntry k e) = entryPair k e`):

* `view_word`: the index word of the table view `st.view sid` is the static word followed by the
  pairs of the local cells (`localPairs`, a filter of the cells);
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
/-- **The boot data of a state**: degrees, seeds and patch (never changed by an activation). -/
structure Static (k : ℕ) where
  /-- The local seed degree. -/
  m : ℕ
  /-- The foreign seed degree. -/
  m' : ℕ
  /-- The local seed. -/
  seed : Seed (polyHashes k) m
  /-- The foreign seed. -/
  foreign : ForeignSeed (polyForeign Sid k) m'
  /-- The boot patch. -/
  patch : List (Σ x : (shape k).Address, (shape k).Value x)

/-- The table view of boot data, with an empty cache. -/
def Static.view {k : ℕ} (s : Static Sid k) : TableView Sid :=
  ⟨k, s.m, s.m', s.seed, s.foreign, s.patch, []⟩

theorem Static.view_injective (k : ℕ) : Function.Injective (Static.view (Sid := Sid) (k := k)) := by
  rintro ⟨m, m', c, f, P⟩ ⟨m₂, m₂', c₂, f₂, P₂⟩ h
  simp only [Static.view, TableView.mk.injEq, true_and] at h
  obtain ⟨rfl, rfl, hc, hf, hP, -⟩ := h
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hP
  rfl

variable (Sid) in
/-- **The static word**: the index word of the boot data's table view. -/
def staticEnc (k : ℕ) : Static Sid k ↪ List Bool :=
  ⟨fun s => TableView.enc Sid s.view, (TableView.enc Sid).injective.comp (Static.view_injective k)⟩

variable (Sid) in
/-- The boot data of `defaultState`. -/
def staticDefault (k : ℕ) : Static Sid k :=
  ⟨0, 0, fun _ _ i => i.elim0, fun _ _ i => i.elim0, []⟩

variable (Sid) in
/-- Decoding the static word (`staticDefault` off the range). -/
def staticDecode (k : ℕ) (w : List Bool) : Static Sid k :=
  (Function.partialInv (staticEnc Sid k) w).getD (staticDefault Sid k)

@[simp] theorem staticDecode_enc (k : ℕ) (s : Static Sid k) :
    staticDecode Sid k (staticEnc Sid k s) = s := by
  rw [staticDecode, Function.partialInv_left (staticEnc Sid k).injective]
  rfl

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
  ⟨st.m, st.m', st.seed, st.foreign, st.patch⟩

/-- A state from boot data, cache and memory. -/
def ofParts {k : ℕ} (s : Static Sid k) (c : CacheList (shape k) Sid) (m : (shape k).Memory) :
    SenderState Sid k :=
  ⟨s.m, s.m', s.seed, s.foreign, s.patch, c, m⟩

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
  rintro ⟨m, m', c, f, P, C, M⟩ ⟨m₂, m₂', c₂, f₂, P₂, C₂, M₂⟩ h
  obtain ⟨hs, h⟩ := Prod.mk.inj h
  obtain ⟨hc, hm⟩ := Prod.mk.inj h
  have hs' := (staticEnc Sid k).injective hs
  simp only [toStatic, Static.mk.injEq] at hs'
  obtain ⟨rfl, rfl, hc', hf', hP'⟩ := hs'
  obtain rfl := eq_of_heq hc'
  obtain rfl := eq_of_heq hf'
  obtain rfl := hP'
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

omit hpe in
theorem enc_view_cache (v : TableView Sid) :
    TableView.enc Sid v = TableView.enc Sid { v with cache := [] } ++
      TableWords.pairsEnc (v.cache.map (TableWords.entryPair v.k)) := by
  obtain ⟨k, m, m', c, f, P, C⟩ := v
  change TableView.dataEnc _ = TableView.dataEnc _ ++ _
  simp [TableView.data, Cslib.Encoding.encProd_apply]

/-- **The index word of the table view** is the static word followed by the local pairs. -/
theorem view_word [DecidableEq Sid] (k : ℕ) (sid : Sid) (st : SenderState Sid k) :
    TableView.enc Sid (st.view sid) =
      staticEnc Sid k (toStatic st) ++
        TableWords.pairsEnc (localPairs pair k (word Global.Session.wire sid)
          (st.cache.map (cell Sid k))) := by
  rw [localPairs_cells hpe, enc_view_cache]
  rfl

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
