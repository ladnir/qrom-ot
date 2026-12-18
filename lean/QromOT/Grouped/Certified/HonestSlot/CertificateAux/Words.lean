import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Codec
import QromOT.Grouped.Certified.Reduction.TableWordsAux.Pair

/-! # X5m2 (words): the table words of the honest certificate and the state projections

**`TableWords Sid`** is the word-level fact about table views that the certificate needs (the
`pair` field of X4m2's `SenderWords`): X4o's word pair `entryPair k e` is a uniform
polynomial-time function of the programmed entry word `setupEntry k e`. It is proved
(`tableWords`, X4w's `entryPair_words`).

Normalizing a static word is polynomial time **without hypothesis** (`static_norm_ppt`): the
stored banks are reparsed (`bankRead_ppt`) and normalized (`normBanks_ppt`; audit 4, fix (b)),
the patch frames filtered (`setupEntry_valid`).

From them, for any input encoding with a unary parameter `k` and a raw state word `w`:

* `norm_ppt`: the normalized state word `stateEnc k (stateDecode k w)`;
* `view_ppt`: the index word of the gate view of the decoded state (`hf` of `view_guarded_ppt`);
* `rows_ppt`: the foreign rows of the decoded state (`hr` of `view_guarded_ppt`);
* `liveNorm_ppt'`: the live word of the decoded state; `readView_ppt`: the read view (`k`, the
  normalized banks, the pairs of the valid patch frames; `readView_data`); `cacheNorm_ppt`: the
  cache word.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode inCode_poly partialInv_some inCode_eq_isSome)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

/-- **The table-word fact of the certificate** (X4m2's `SenderWords.pair`; proved,
`tableWords`). The session type only fixes the namespace of the certificate. -/
structure TableWords (_Sid : Type) : Prop where
  /-- Entry words convert to X4o's word pairs in uniform polynomial time. -/
  pair : ∃ pair : ℕ × List Bool → List Bool × List Bool,
    ComputableInPolyTime pair (encProd encUnary encBits) (encProd encBits encBits) ∧
      ∀ k (e : Wire.Entry k), pair (k, setupEntry k e) = TableWords.entryPair k e

variable (Sid : Type) [Global.Session Sid]

omit [Global.Session Sid] in
/-- **The table words hold** (X4w's `entryPair_words`). -/
theorem tableWords : TableWords Sid := ⟨entryPair_words⟩

variable {Sid}

/-! ### The table view and the rows of a state -/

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
  obtain ⟨k, l, f, P, C⟩ := v
  change TableView.dataEnc _ = TableView.dataEnc _ ++ _
  simp [TableView.data, Cslib.Encoding.encProd_apply]

/-- **The index word of the gate view** is the index word of the read view followed by the local
pairs. -/
theorem view_word [DecidableEq Sid] (k : ℕ) (sid : Sid) (st : HonestState Sid k) :
    TableView.enc Sid (st.view sid) =
      TableView.enc Sid st.readView ++
        TableWords.pairsEnc (localPairs pair k (word Global.Session.wire sid)
          (st.cache.map (cell Sid k))) := by
  rw [localPairs_cells hpe, enc_view_cache]
  rfl

omit [Global.Session Sid] in
/-- **The word pairs of a decoded patch**: the valid entry frames, converted by `pair`. -/
theorem patchDecode_pairs (k : ℕ) (v : List Bool) :
    (patchDecode k v).map (TableWords.entryPair k) =
      ((frames v).filter (inCode (setupEntry k))).map fun f => pair (k, f) := by
  rw [← patchDecode_entries, List.map_map]
  exact List.map_congr_left fun e _ => (hpe k e).symm

/-- **The index word data of the read view of a decoded state**: `k`, the normalized banks, the
pairs of the valid patch frames, no cache. -/
theorem readView_data (k : ℕ) (w : List Bool) :
    TableView.data (stateDecode Sid k w).readView =
      (k, (staticBanks Sid k (staticPart w)).1, (staticBanks Sid k (staticPart w)).2,
        ((frames (dropDelimited (dropDelimited (staticPart w)))).filter
          (inCode (setupEntry k))).map (fun f => pair (k, f)), []) := by
  rw [← patchDecode_pairs hpe]
  rfl

/-- **The foreign rows of a state** are its cells, re-addressed and padded. -/
theorem rows_eq (k : ℕ) (st : HonestState Sid k) :
    st.rows = (st.cache.map (cell Sid k)).map fun t => rowOf t.1 (answerSize k) (pair (k, t.2)) := by
  rw [HonestState.rows, foreignRows, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨⟨t, x⟩, v⟩ := e
  change _ = rowOf _ _ (pair (k, setupEntry k ⟨x, v⟩))
  rw [hpe]
  exact entryRow_pair k t ⟨x, v⟩

end Pair

/-! ### Cells on words -/

/-- The cell read off a frame. -/
def cellSplit (f : List Bool) : Cell := (undelimit f, dropDelimited f)

theorem cellRead_cell (k : ℕ) (f : List Bool) :
    (cellRead Sid k f).map (cell Sid k) = if cellValid Sid k f then some (cellSplit f) else none := by
  have h := cellRead_spec (Sid := Sid) k f
  cases hr : cellRead Sid k f with
  | none =>
    rw [hr, Option.map_none] at h
    rw [Option.map_none]
    cases hv : cellValid Sid k f
    · rfl
    · rw [hv] at h; simp at h
  | some e =>
    rw [hr, Option.map_some] at h
    have hv : cellValid Sid k f = true := by
      cases hv : cellValid Sid k f
      · rw [hv] at h; simp at h
      · rfl
    rw [hv, if_pos rfl, Option.some.injEq] at h
    rw [Option.map_some, hv, if_pos rfl, Option.some.injEq, cellSplit]
    have h1 := congrArg undelimit h
    have h2 := congrArg dropDelimited h
    rw [cellEnc_apply, cellNorm, undelimit_delimit_append, undelimit_delimit_append] at h1
    rw [cellEnc_apply, cellNorm, dropDelimited_delimit_append, dropDelimited_delimit_append] at h2
    rw [← h1, ← h2]
    rfl

/-- **The cells of a decoded cache** are the valid frames, split. -/
theorem cacheDecode_cells (k : ℕ) (v : List Bool) :
    (cacheDecode Sid k v).map (cell Sid k) = ((frames v).filter (cellValid Sid k)).map cellSplit := by
  unfold cacheDecode
  induction frames v with
  | nil => rfl
  | cons a xs ih =>
    have h := cellRead_cell (Sid := Sid) k a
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
      rw [hv, if_pos rfl, Option.some.injEq] at h
      simp only [hv, ↓reduceIte, List.map_cons, h, ih]

/-! ### Polynomial time -/

theorem cellValid_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => cellValid Sid x.1 x.2)
    (encProd encUnary encBits) encBool := by
  have hs : ComputableInPolyTime (fun x : ℕ × List Bool =>
      inCode (word (Global.Session.wire (Sid := Sid))) (undelimit x.2)) (encProd encUnary encBits)
      encBool := (inCode_poly _).comp (ComputableInPolyTime.undelimit.comp (snd _ _))
  have he : ComputableInPolyTime (fun x : ℕ × List Bool =>
      inCode (setupEntry x.1) (dropDelimited x.2)) (encProd encUnary encBits) encBool :=
    setupEntry_valid.comp ((fst _ _).prod (ComputableInPolyTime.dropDelimited.comp (snd _ _)))
  refine (hs.ite he (const false)).of_enc_eq fun x => ?_
  unfold cellValid
  cases inCode (word (Global.Session.wire (Sid := Sid))) (undelimit x.2) <;> rfl

theorem cellNorm_ppt {X : Type} {enc : X ↪ List Bool} :
    ComputableInPolyTime (fun p : X × List Bool => cellNorm p.2) (encProd enc encBits) encBits :=
  bitsAppend (ComputableInPolyTime.delimit.comp (ComputableInPolyTime.undelimit.comp (snd _ _)))
    (ComputableInPolyTime.dropDelimited.comp (snd _ _))

theorem cellSplit_ppt {X : Type} {enc : X ↪ List Bool} :
    ComputableInPolyTime (fun p : X × List Bool => cellSplit p.2) (encProd enc encBits)
      (encProd encBits encBits) :=
  (ComputableInPolyTime.undelimit.comp (snd _ _)).prod
    (ComputableInPolyTime.dropDelimited.comp (snd _ _))

/-- **The banks of a static word**, reparsed and normalized, in polynomial time
(`bankRead_ppt`, `normBanks_ppt`). -/
theorem staticBanks_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => staticBanks Sid x.1 x.2)
    (encProd encUnary encBits) (encProd bankEncoding bankEncoding) :=
  (normBanks_ppt Sid).comp' (g := fun x : ℕ × List Bool =>
      (x.1, bankRead (undelimit x.2), bankRead (undelimit (dropDelimited x.2))))
    ((fst _ _).prod ((bankRead_ppt.comp (ComputableInPolyTime.undelimit.comp (snd _ _))).prod
      (bankRead_ppt.comp (ComputableInPolyTime.undelimit.comp
        (ComputableInPolyTime.dropDelimited.comp (snd _ _))))))

/-- **Static words normalize in uniform polynomial time** (`staticNorm_eq`: the normalized
banks, then the valid entry frames of the patch part). -/
theorem static_norm_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => staticNorm Sid x.1 x.2)
    (encProd encUnary encBits) encBits := by
  have hb := staticBanks_ppt (Sid := Sid)
  have hf := filterWith (test := fun q : ℕ × List Bool => inCode (setupEntry q.1) q.2)
    setupEntry_valid (fst _ _) (computableInPolyTime_frames.comp
      (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp
        (snd encUnary encBits))))
  refine (hb.fst'.prod (hb.snd'.prod hf)).of_enc_eq fun x => ?_
  rw [encBits_apply, staticNorm_eq]
  rfl

section Input
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {v w : X → List Bool}
  (hk : ComputableInPolyTime k enc encUnary)
include hk

/-- The valid frames of a cache word. -/
theorem validFrames_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => (frames (v x)).filter (cellValid Sid (k x))) enc (encList encBits) :=
  filterWith (test := fun p : ℕ × List Bool => cellValid Sid p.1 p.2) cellValid_ppt hk
    (computableInPolyTime_frames.comp hv)

theorem cacheNorm_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => cacheNorm Sid (k x) (v x)) enc encBits :=
  (mapWithInput (f := fun _ f => cellNorm f) (validFrames_ppt hk hv) cellNorm_ppt).of_enc_eq
    fun _ => rfl

/-- The cells of the cache word, split. -/
theorem cells_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => (cacheDecode Sid (k x) (v x)).map (cell Sid (k x))) enc
      (encList (encProd encBits encBits)) := by
  simp_rw [cacheDecode_cells]
  exact mapWithInput (f := fun _ f => cellSplit f) (validFrames_ppt hk hv) cellSplit_ppt

omit [Global.Session Sid] in
/-- The normalized live word. -/
theorem liveWord_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => word (liveCode (k x)) (liveDecode (k x) (v x))) enc encBits :=
  liveNorm_ppt.comp (hk.prod hv)

variable (hw : ComputableInPolyTime w enc encBits)
include hw

/-- **The live word of the decoded state.** -/
theorem live_ppt :
    ComputableInPolyTime (fun x => word (liveCode (k x)) (toLive (stateDecode Sid (k x) (w x))))
      enc encBits :=
  liveWord_ppt hk (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp hw))

/-- **The normalized static word** (no hypothesis: banks reparsed and normalized,
`staticNorm_eq`). -/
theorem static_ppt :
    ComputableInPolyTime (fun x => staticNorm Sid (k x) (staticPart (w x))) enc encBits :=
  static_norm_ppt.comp' (g := fun x => (k x, staticPart (w x)))
    (hk.prod (ComputableInPolyTime.undelimit.comp hw))

/-- The normalized static word (the table words are not used). -/
theorem static_ppt' (_W : TableWords Sid) :
    ComputableInPolyTime (fun x => staticNorm Sid (k x) (staticPart (w x))) enc encBits :=
  static_ppt hk hw

variable (W : TableWords Sid)
include W

/-- **The index word of the read view of the decoded state** (`readView_data`: `k`, the
normalized banks, the pairs of the valid patch frames). -/
theorem readView_ppt :
    ComputableInPolyTime (fun x => (stateDecode Sid (k x) (w x)).readView) enc (TableView.enc Sid) := by
  obtain ⟨pair, hp, hpe⟩ := W.pair
  have hs := ComputableInPolyTime.undelimit.comp hw
  have hb := (staticBanks_ppt (Sid := Sid)).comp' (g := fun x => (k x, staticPart (w x))) (hk.prod hs)
  have hf := filterWith (test := fun q : ℕ × List Bool => inCode (setupEntry q.1) q.2)
    setupEntry_valid hk (computableInPolyTime_frames.comp
      (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp hs)))
  have hm := mapWithInput (f := fun x f => pair (k x, f)) hf
    (hp.comp ((hk.comp (fst _ _)).prod (snd _ _)))
  refine (hk.prod (hb.fst'.prod (hb.snd'.prod (hm.prod
    (const (encOut := TableWords.pairsEnc) ([] : TableWords.Pairs)))))).of_enc_eq fun x => ?_
  change TableView.dataEnc (TableView.data _) = _
  rw [readView_data hpe]
  rfl

/-- **The index word of the read view of the decoded state**, as a word. -/
theorem readWord_ppt :
    ComputableInPolyTime (fun x => TableView.enc Sid (stateDecode Sid (k x) (w x)).readView) enc
      encBits :=
  (readView_ppt hk hw W).of_enc_eq fun _ => rfl

omit W in
/-- **The normalized state word** (the table words are not used). -/
theorem norm_ppt (_W : TableWords Sid) :
    ComputableInPolyTime (fun x => stateEnc Sid (k x) (stateDecode Sid (k x) (w x))) enc encBits := by
  have ha := static_ppt (Sid := Sid) hk hw
  have hb : ComputableInPolyTime (fun x => cacheNorm Sid (k x) (cachePart (w x))) enc encBits :=
    cacheNorm_ppt hk
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hw))
  have hc := liveWord_ppt hk (v := fun x => livePart (w x))
    (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp hw))
  exact (ha.prod (hb.prod hc)).of_enc_eq fun x => by rw [encBits_apply, stateEnc_decode]

/-- **The gate view of the decoded state** (`hf` of `view_guarded_ppt`). -/
theorem view_ppt [DecidableEq Sid] (sid : Sid) :
    ComputableInPolyTime (fun x => (stateDecode Sid (k x) (w x)).view sid) enc (TableView.enc Sid) := by
  obtain ⟨pair, hp, hpe⟩ := W.pair
  have hc := cells_ppt (Sid := Sid) hk (ComputableInPolyTime.undelimit.comp
    (ComputableInPolyTime.dropDelimited.comp hw))
  have hsw : ComputableInPolyTime (fun p : X × Cell => decide (p.2.1 ∈ [word Global.Session.wire sid]))
      (encProd enc (encProd encBits encBits)) encBool :=
    decide_mem (encA := encBits) (const _) (snd _ _).fst'
  have hl := filterWithInput (test := fun _ (t : Cell) => decide (t.1 ∈ [word Global.Session.wire sid]))
    hc hsw
  have hm := mapWithInput (f := fun x (t : Cell) => pair (k x, t.2)) hl
    (hp.comp ((hk.comp (fst _ _)).prod (snd _ _).snd'))
  refine (bitsAppend (readWord_ppt hk hw W) (hm.of_enc_eq (encD := encBits)
    (g := fun x => TableWords.pairsEnc ((((cacheDecode Sid (k x) (cachePart (w x))).map
      (cell Sid (k x))).filter fun t => decide (t.1 ∈ [word Global.Session.wire sid])).map
        fun t => pair (k x, t.2))) fun _ => rfl)).of_enc_eq fun x => ?_
  rw [view_word hpe]
  change _ = TableView.enc Sid (stateDecode Sid (k x) (w x)).readView ++ TableWords.pairsEnc _
  refine congrArg (fun l : List Cell => TableView.enc Sid (stateDecode Sid (k x) (w x)).readView ++
    TableWords.pairsEnc (l.map fun t => pair (k x, t.2))) ?_
  refine List.filter_congr fun t _ => ?_
  by_cases h : t.1 = word Global.Session.wire sid <;> simp [h]

/-- **The foreign rows of the decoded state** (`hr` of `view_guarded_ppt`). -/
theorem rows_ppt :
    ComputableInPolyTime (fun x => (stateDecode Sid (k x) (w x)).rows) enc rowsEncoding := by
  obtain ⟨pair, hp, hpe⟩ := W.pair
  have hc := cells_ppt (Sid := Sid) hk (ComputableInPolyTime.undelimit.comp
    (ComputableInPolyTime.dropDelimited.comp hw))
  have hk' : ComputableInPolyTime (fun p : X × Cell => k p.1) (encProd enc (encProd encBits encBits))
      encUnary := hk.comp (fst _ _)
  have hm := mapWithInput (f := fun x (t : Cell) => rowOf t.1 (answerSize (k x)) (pair (k x, t.2))) hc
    (rowOf_ppt.comp (((snd _ _).fst'.prod (answerSize_ppt.comp hk')).prod
      (hp.comp (hk'.prod (snd _ _).snd'))))
  refine hm.of_enc_eq fun x => ?_
  rw [rows_eq hpe]
  rfl

end Input

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
