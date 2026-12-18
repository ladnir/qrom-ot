import QromOT.Grouped.Certified.Reduction.Gate.CircuitAux.Word
import QromOT.Grouped.Certified.Seeded.ForeignPoly
import QromOT.Grouped.Certified.Reduction.TableAux.Overlay

/-! # X4g1: the typed parameter of the gate and the word lemmas

* Overlays, first entry of a key winning (`List.dlookup`): the local table seen by the caller is
  `overlay l (table c)` (X4o's `Certified.overlay`, `Reduction/TableAux/Overlay.lean`) for the
  local entries `l` (for a `TableView` `a`, `l = a.cache ++ a.patch`, `overlay_append`); the
  foreign table is `foreignOverlay l' (foreignTable c')` for the foreign entries `l'`.
* `localBank k c`, `foreignBank k c'`: the twelve bank entries (`tagWord`, `addressQuery`) of
  the seeds `c` of `Seeded.polyHashes k` and `c'` of `Seeded.polyForeign Sid k`.
* `localRows k sid l`, `foreignRows k l'`: the overlay rows (address word, answer word).
* `gateParam k sid c c' l l'`: the public parameter.

Word lemmas used by `Circuit.lean`: `lookup_localRows`, `lookup_foreignRows` (the scan of the
rows is `dlookup`), `lookup_localBank`, `lookup_foreignBank` (the tag word selects the purpose's
entry), `drop_address` (the input field of an address word), `answerEmb_reply` (the truncated
polynomial word is the answer word).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords
open FS.Seeded FS.Growing
open scoped Classical

/-! ### Overlays -/

/-- Scanning the rows of a list of entries under an injective key word is `dlookup`. -/
theorem lookup_rows {ι : Type} [DecidableEq ι] {V : ι → Type} (key : ι → List Bool)
    (hkey : Function.Injective key) (val : ∀ i, V i → List Bool) (l : List (Σ i, V i)) (i : ι) :
    (l.map fun e => (key e.1, val e.1 e.2)).lookup (key i) = (l.dlookup i).map (val i) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨j, v⟩ := e
    by_cases h : i = j
    · subst h
      simp [List.dlookup_cons_eq]
    · have hk : (key i == key j) = false := beq_eq_false_iff_ne.mpr fun e => h (hkey e)
      simp only [List.map_cons, List.lookup, hk, List.dlookup_cons_ne l ⟨j, v⟩ h, ih]

/-- A tag word selects its entry of a bank built over all tags. -/
theorem lookup_ofFn {n : ℕ} {β : Type} (t : Fin n → List Bool) (ht : Function.Injective t)
    (f : Fin n → β) (i : Fin n) : (List.ofFn fun j => (t j, f j)).lookup (t i) = some (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i using Fin.cases with
    | zero => simp [List.lookup]
    | succ i =>
      have hk : (t i.succ == t 0) = false :=
        beq_eq_false_iff_ne.mpr fun e => Fin.succ_ne_zero i (ht e)
      simp only [List.lookup, hk]
      exact ih (fun j => t j.succ) (ht.comp (Fin.succ_injective _)) (fun j => f j.succ) i

/-! ### The typed parameter -/

variable {Sid : Type} [Session Sid]

/-- An entry of the local overlay. -/
abbrev Entry (k : ℕ) := Σ x : (shape k).Address, (shape k).Value x

/-- An entry of the foreign overlay (programmed cache). -/
abbrev ForeignEntry (Sid : Type) (k : ℕ) := Σ p : Sid × (shape k).Address, (shape k).Value p.2

/-- **The foreign overlay**: a foreign table overwritten by a list of entries, the first entry
of a key winning (the foreign analogue of `Certified.overlay`). -/
def foreignOverlay [DecidableEq Sid] {k : ℕ} (l : List (ForeignEntry Sid k))
    (G : Base (shape k) Sid) : Base (shape k) Sid :=
  fun p => (l.dlookup p).getD (G p)

/-- The local query parameter of purpose `d`. -/
def localQuery (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) (d : Purpose) : QueryData :=
  addressQuery (fieldWidth_ne k d) (inputCode k d).width (answerCode k d).width (c d ())

variable (Sid) in
/-- The foreign query parameter of purpose `d`. -/
def foreignQuery (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) (d : Purpose) :
    QueryData :=
  addressQuery (foreignWidth_ne (Sid := Sid) k d)
    ((Session.wire (Sid := Sid)).width + (inputCode k d).width) (answerCode k d).width (c d ())

/-- The local bank: the query parameter of every purpose under its tag word. -/
def localBank (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) : Bank :=
  List.ofFn fun i : Fin 12 => (tagWord i, localQuery k c (purposeIndex.symm i))

/-- The foreign bank. -/
def foreignBank (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) : Bank :=
  List.ofFn fun i : Fin 12 => (tagWord i, foreignQuery Sid k c (purposeIndex.symm i))

/-- The row of an answer at an address. -/
def entryRow (k : ℕ) (p : Sid × (shape k).Address) (v : (shape k).Value p.2) :
    List Bool × List Bool :=
  (word (addressCode Sid k) p, List.ofFn (answerEmb k p.2 v))

/-- The local overlay rows, all in the target session. -/
def localRows (k : ℕ) (sid : Sid) (l : List (Entry k)) : Rows :=
  l.map fun e => entryRow k (sid, e.1) e.2

/-- The foreign overlay rows. -/
def foreignRows (k : ℕ) (l : List (ForeignEntry Sid k)) : Rows :=
  l.map fun e => entryRow k e.1 e.2

/-- **The public parameter of the gate.** -/
def gateParam (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (l : List (Entry k))
    (l' : List (ForeignEntry Sid k)) : GateData :=
  ((k, word Session.wire sid),
    ((localBank k c, localRows k sid l), (foreignBank k c', foreignRows k l')))

/-! ### Word lemmas -/

theorem tagWord_fin_injective : Function.Injective (fun i : Fin 12 => tagWord i) := by
  intro i j h
  have := @tagWord_injective (purposeIndex.symm i) (purposeIndex.symm j) (by simpa using h)
  simpa using this

theorem lookup_localBank (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) (d : Purpose) :
    (localBank k c).lookup (tagWord (purposeIndex d)) = some (localQuery k c d) := by
  rw [localBank, lookup_ofFn (fun i : Fin 12 => tagWord i) tagWord_fin_injective
    (fun i => localQuery k c (purposeIndex.symm i)), Equiv.symm_apply_apply]

theorem lookup_foreignBank (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m)
    (d : Purpose) :
    (foreignBank k c).lookup (tagWord (purposeIndex d)) = some (foreignQuery Sid k c d) := by
  rw [foreignBank, lookup_ofFn (fun i : Fin 12 => tagWord i) tagWord_fin_injective
    (fun i => foreignQuery Sid k c (purposeIndex.symm i)), Equiv.symm_apply_apply]

theorem lookup_localRows (k : ℕ) (sid : Sid) (l : List (Entry k)) (x : (shape k).Address) :
    (localRows k sid l).lookup (word (addressCode Sid k) (sid, x)) =
      (l.dlookup x).map fun v => List.ofFn (answerEmb k x v) :=
  lookup_rows (V := (shape k).Value) (fun x => word (addressCode Sid k) (sid, x))
    (fun _ _ h => congrArg Prod.snd ((word (addressCode Sid k)).injective h))
    (fun x v => List.ofFn (answerEmb k x v)) l x

theorem lookup_foreignRows [DecidableEq Sid] (k : ℕ) (l : List (ForeignEntry Sid k))
    (p : Sid × (shape k).Address) :
    (foreignRows k l).lookup (word (addressCode Sid k) p) =
      (l.dlookup p).map fun v => List.ofFn (answerEmb k p.2 v) :=
  lookup_rows (V := fun p : Sid × (shape k).Address => (shape k).Value p.2)
    (word (addressCode Sid k)) (word (addressCode Sid k)).injective
    (fun p v => List.ofFn (answerEmb k p.2 v)) l p

/-- The input field of an address word (after the session and the tag). -/
theorem drop_address (k : ℕ) (t : Sid) (d : Purpose) (x : (shape k).Input d) :
    (word (addressCode Sid k) (t, ⟨d, x⟩)).drop (headWidth Sid) =
      word (inputCode k d) x ++ List.replicate (inputMax k - (inputCode k d).width) false := by
  rw [address_word, List.append_assoc, List.append_assoc, headWidth,
    ← length_word Session.wire t, ← length_tagWord (purposeIndex d), ← List.length_append,
    ← List.append_assoc, List.drop_left]

/-- Reading the `j`-th bit of a word, as the gate does. -/
theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (j : Fin n) :
    (List.ofFn f).getD j.val false = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **The truncated polynomial word is the answer word** of the decoded reply. -/
theorem answerEmb_reply (k : ℕ) (d : Purpose) (x : (shape k).Input d) (w : List Bool)
    (j : Fin (answerSize k)) :
    answerEmb k ⟨d, x⟩ ((coords k d).reply fun i => w.getD i.val false) j =
      (w.take (answerCode k d).width).getD j.val false := by
  have henc : (answerCode k d).enc ((coords k d).reply fun i => w.getD i.val false) =
      fun i => w.getD i.val false :=
    (Equiv.ofBijective _ ⟨(answerCode k d).enc.injective, answer_full k d⟩).apply_symm_apply _
  rw [← getD_ofFn (answerEmb k ⟨d, x⟩ _) j, answer_word]
  change ((List.ofFn ((answerCode k d).enc _)) ++ _).getD _ _ = _
  rw [henc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_ofFn,
    List.getElem?_take, List.length_ofFn, List.getElem?_replicate]
  by_cases hj : j.val < (answerCode k d).width
  · simp [hj]
  · simp [hj]

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
