import QromOT.Grouped.Certified.Sender.CertificateAux.Boot

/-! # X4m2 (words): the word facts of the sender certificate and the state projections

**`SenderWords Sid`** collects the two word-level facts of the certificate:

* `pair`: X4o's word pair `entryPair k e` is a uniform polynomial-time function of the programmed
  entry word `setupEntry k e` (proved: `entryPair_words`, `Reduction/TableWordsAux/Pair.lean`);
* `boot`: the boot `bootFrom` followed by the state code is uniform polynomial time (tape
  decoding, the moduli copied from the side word, `challengeOf ∘ assembleWord`, `tapePatch` over
  the canonical lists, the memory).

The old `static` field (audit 4: unprovable, it computes the least irreducible moduli) is gone:
the static word now stores plain bank words and is normalized by re-parsing
(`staticNorm_ppt`, unconditional: `bankRead`, `normBanks`, valid entry frames).

For any input encoding with a unary parameter `k` and a raw state word `w`:

* `norm_ppt`: the normalized state word `stateEnc k (stateDecode k w)`;
* `view_ppt`: the index word of the table view of the decoded state (`hf` of `view_guarded_ppt`);
* `rows_ppt`: the foreign rows of the decoded state (`hr` of `view_guarded_ppt`);
* `mem_ppt`: the memory word of the decoded state; `static_ppt'`, `cacheNorm_ppt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode inCode_poly partialInv_some inCode_eq_isSome)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable (Sid : Type) [Global.Session Sid]

/-- **The word facts of the sender certificate.** -/
structure SenderWords : Prop where
  /-- Entry words convert to X4o's word pairs in uniform polynomial time. -/
  pair : ∃ pair : ℕ × List Bool → List Bool × List Bool,
    ComputableInPolyTime pair (encProd encUnary encBits) (encProd encBits encBits) ∧
      ∀ k (e : Wire.Entry k), pair (k, setupEntry k e) = TableWords.entryPair k e
  /-- The boot, followed by the state code, is uniform polynomial time. -/
  boot : ComputableInPolyTime (fun x : ℕ × List Bool => stateEnc Sid x.1 (bootFrom Sid x.1 x.2))
    (encProd encUnary encBits) encBits

variable {Sid}

/-! ### Cells on words -/

/-- The cell read off a frame. -/
def cellSplit (f : List Bool) : Cell := (undelimit f, dropDelimited f)

theorem cellRead_cell (k : ℕ) (f : List Bool) :
    (cellRead Sid k f).map (cell Sid k) = if cellValid Sid k f then some (cellSplit f) else none := by
  unfold cellRead cellValid
  rw [inCode_eq_isSome, inCode_eq_isSome]
  cases h₁ : Function.partialInv (word (Global.Session.wire (Sid := Sid))) (undelimit f) with
  | none => simp
  | some t =>
    cases h₂ : Function.partialInv (setupEntry k) (dropDelimited f) with
    | none => simp
    | some e =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [cellSplit, ← partialInv_some _ _ t h₁, ← partialInv_some _ _ e h₂]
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
      simp only [hv, ↓reduceIte, Option.some.injEq] at h
      simp only [hv, ↓reduceIte, List.map_cons, h, ih]

/-- **The patch entry words of a decoded patch** are the valid frames. -/
theorem patch_frames (k : ℕ) (v : List Bool) :
    (Wire.writesDecode (setupEntry k) v).map (setupEntry k) =
      (frames v).filter (inCode (setupEntry k)) := by
  unfold Wire.writesDecode
  induction frames v with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    cases h : Function.partialInv (setupEntry k) a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some (setupEntry k) a x h]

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

theorem memNorm_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => word (memoryCodeX2.code (k x))
      (readWord (memoryCodeX2.code (k x)) (memoryCodeX2.dflt (k x)) (v x))) enc encBits := by
  have h := QromOT.BatchOT.Global.CertifiedPartyUniform.normalize_ppt memoryCodeX2.code
    memoryCodeX2.dflt memoryCodeX2.valid memoryCodeX2.dflt_ppt
  have h2 := h.comp (hk.prod hv)
  exact h2

/-- The banks read off a static word, normalized. -/
theorem banks_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => staticBanks Sid (k x) (v x)) enc
      (encProd bankEncoding bankEncoding) :=
  (normBanks_ppt Sid).comp (hk.prod ((bankRead_ppt.comp (ComputableInPolyTime.undelimit.comp hv)).prod
    (bankRead_ppt.comp (ComputableInPolyTime.undelimit.comp
      (ComputableInPolyTime.dropDelimited.comp hv)))))

/-- The entry words of the patch read off a static word: its valid entry frames. -/
theorem patchWords_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => (staticDecode Sid (k x) (v x)).patch.map (setupEntry (k x))) enc
      (encList encBits) := by
  have h := filterWith (test := fun q : ℕ × List Bool => inCode (setupEntry q.1) q.2)
    setupEntry_valid hk (computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.dropDelimited.comp hv)))
  convert h using 1
  funext x
  exact patch_frames (k x) _

/-- **Static words normalize in polynomial time** (re-parsing; no modulus is computed). -/
theorem staticNorm_ppt (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => staticNorm Sid (k x) (v x)) enc encBits := by
  have hb := banks_ppt (Sid := Sid) hk hv
  have hp := patchWords_ppt (Sid := Sid) hk hv
  exact (hb.fst'.prod (hb.snd'.prod hp)).of_enc_eq (encD := encBits) fun _ => rfl

variable (hw : ComputableInPolyTime w enc encBits)
include hw

theorem static_ppt' :
    ComputableInPolyTime (fun x => staticNorm Sid (k x) (undelimit (w x))) enc encBits :=
  staticNorm_ppt hk (ComputableInPolyTime.undelimit.comp hw)

/-- **The normalized state word.** -/
theorem norm_ppt :
    ComputableInPolyTime (fun x => stateEnc Sid (k x) (stateDecode Sid (k x) (w x))) enc encBits := by
  have ha := static_ppt' (Sid := Sid) hk hw
  have hb : ComputableInPolyTime (fun x => cacheNorm Sid (k x) (undelimit (dropDelimited (w x))))
      enc encBits := cacheNorm_ppt hk
    (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hw))
  have hc := memNorm_ppt hk (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.dropDelimited.comp hw))
  have h := ha.prod (hb.prod hc)
  refine h.of_enc_eq fun x => ?_
  rw [encBits_apply, stateEnc_decode]
  rfl

/-- **The memory word of the decoded state.** -/
theorem mem_ppt :
    ComputableInPolyTime (fun x => word (memoryCodeX2.code (k x)) (stateDecode Sid (k x) (w x)).memory)
      enc encBits :=
  memNorm_ppt hk (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp hw))

variable (W : SenderWords Sid)
include W

/-- **The table view of the decoded state** (`hf` of `view_guarded_ppt`). -/
theorem view_ppt [DecidableEq Sid] (sid : Sid) :
    ComputableInPolyTime (fun x => (stateDecode Sid (k x) (w x)).view sid) enc (TableView.enc Sid) := by
  obtain ⟨pair, hp, hpe⟩ := W.pair
  have hu := ComputableInPolyTime.undelimit.comp hw
  have hb := banks_ppt (Sid := Sid) hk hu
  have hpw := patchWords_ppt (Sid := Sid) hk hu
  have hpp := mapWithInput (f := fun x e => pair (k x, e)) hpw
    (hp.comp ((hk.comp (fst _ _)).prod (snd _ _)))
  have hc := cells_ppt (Sid := Sid) hk (ComputableInPolyTime.undelimit.comp
    (ComputableInPolyTime.dropDelimited.comp hw))
  have hsw : ComputableInPolyTime (fun p : X × Cell => decide (p.2.1 ∈ [word Global.Session.wire sid]))
      (encProd enc (encProd encBits encBits)) encBool :=
    decide_mem (encA := encBits) (const _) (snd _ _).fst'
  have hl := filterWithInput (test := fun _ (t : Cell) => decide (t.1 ∈ [word Global.Session.wire sid]))
    hc hsw
  have hm := mapWithInput (f := fun x (t : Cell) => pair (k x, t.2)) hl
    (hp.comp ((hk.comp (fst _ _)).prod (snd _ _).snd'))
  have hd : ComputableInPolyTime (fun x => TableView.data ((stateDecode Sid (k x) (w x)).view sid))
      enc TableView.dataEnc := by
    convert hk.prod (hb.fst'.prod (hb.snd'.prod (hpp.prod hm))) using 1
    funext x
    have hl : ∀ l : List Cell, localPairs pair (k x) (word Global.Session.wire sid) l =
        (l.filter fun t => decide (t.1 ∈ [word Global.Session.wire sid])).map
          fun t => pair (k x, t.2) := by
      intro l
      unfold localPairs
      congr 1
      refine List.filter_congr fun t _ => ?_
      simp only [List.mem_singleton]
      cases h : t.1 == word Global.Session.wire sid
      · exact (decide_eq_false fun h' => by simp [h'] at h).symm
      · exact (decide_eq_true (beq_iff_eq.mp h)).symm
    rw [view_data hpe, hl]
    rfl
  exact hd.of_enc_eq fun _ => rfl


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

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
