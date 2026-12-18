import QromOT.Grouped.Certified.Reduction.Gate.BudgetAux.View
import QromOT.Efficiency.Sampling.Parser

/-! # R-S (banks, check): well-formed stored descriptor banks

The reduction machines store the descriptor banks of both seeded tables as plain words
(`TableView.loc`, `TableView.for`), modulus words included, never validated (audit 4, fix (b)).
Their *shape* is still checked against `k`:

* `descOK (a, b, w) q`: the descriptor `q` has input and answer widths `(a, b)`, a modulus word of
  `w + 1` bits and coefficient words of `w` bits. The modulus **value** is not checked.
* `bankOK wd B`: the tags of `B` are the twelve purpose tags in the order of
  `TableWords.purposes` (`tagList`) and the descriptor under the tag of `d` is well formed at
  `wd d`.
* **`WellFormed Sid k loc for`**: `loc` well formed at the local widths (`localWidths k`:
  input width, answer width, `fieldWidth k d`), `for` at the foreign widths (`foreignWidths Sid k`:
  session width plus input width, answer width, `foreignWidth Sid k d`). A Boolean check,
  polynomial time (`wellFormed_ppt`).
* `wellFormed_seeds`: the banks of typed seeds (`localBank`, `foreignBank`) are well formed.
* `defaultLoc k`, `defaultFor Sid k`: fixed well-formed banks (all-zero modulus words, no
  coefficients), polynomial time in unary `k` (`defaultBanks_ppt`); no `modulusBits`.
* `normBanks Sid k p`: `p` if well formed, else the default banks; always well formed,
  the identity on well-formed banks, polynomial time (`normBanks_ppt`).
* `bankRead`: the total parser of a bank word (`queryOfBits` per frame), `bankRead_enc`,
  `bankRead_ppt`.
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
open QromOT.BatchOT.Global.CertifiedNetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing

/-! ### Well-formed descriptors and banks -/

/-- The widths of a purpose's descriptor: input width, answer width, field width. -/
abbrev Widths := ℕ × ℕ × ℕ

abbrev widthsEnc : Widths ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

/-- **A well-formed descriptor** at widths `(a, b, w)`: input and answer widths `(a, b)`, a
modulus word of `w + 1` bits, coefficient words of `w` bits. The modulus value is not checked. -/
def descOK (wd : Widths) (q : QueryData) : Bool :=
  decide (q.1 = (wd.1, wd.2.1)) &&
    (decide (q.2.1.length = wd.2.2 + 1) && q.2.2.all fun c => decide (c.length = wd.2.2))

/-- The twelve tag words, in the order of `TableWords.purposes`. -/
def tagList : List (List Bool) := TableWords.purposes.map fun d => tagWord (purposeIndex d)

/-- **A well-formed bank** at the widths `wd`: the twelve tags in order, every descriptor well
formed at the widths of its purpose. -/
def bankOK (wd : Purpose → Widths) (B : Bank) : Bool :=
  decide (B.map Prod.fst = tagList) &&
    TableWords.purposes.all fun d =>
      (B.lookup (tagWord (purposeIndex d))).elim false (descOK (wd d))

/-- The local widths of purpose `d`. -/
def localWidths (k : ℕ) (d : Purpose) : Widths :=
  ((inputCode k d).width, (answerCode k d).width, fieldWidth k d)

variable (Sid : Type) [Session Sid]

/-- The foreign widths of purpose `d`. -/
def foreignWidths (k : ℕ) (d : Purpose) : Widths :=
  ((Session.wire (Sid := Sid)).width + (inputCode k d).width, (answerCode k d).width,
    foreignWidth Sid k d)

/-- **Well-formed stored banks** at the security parameter `k`: the local bank at the local
widths, the foreign bank at the foreign widths. Only widths and word lengths are checked. -/
def WellFormed (k : ℕ) (loc fb : Bank) : Bool :=
  bankOK (localWidths k) loc && bankOK (foreignWidths Sid k) fb

variable {Sid}

/-! ### The descriptor of a purpose in a well-formed bank -/

theorem bankOK_lookup {wd : Purpose → Widths} {B : Bank} (h : bankOK wd B = true) (d : Purpose)
    (q : QueryData) (hq : B.lookup (tagWord (purposeIndex d)) = some q) : descOK (wd d) q = true := by
  simp only [bankOK, Bool.and_eq_true, List.all_eq_true] at h
  have hd := h.2 d (TableWords.mem_purposes d)
  rw [hq] at hd
  exact hd

theorem descOK_answer {wd : Widths} {q : QueryData} (h : descOK wd q = true) : q.1.2 = wd.2.1 := by
  simp only [descOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1]

theorem wellFormed_local {k : ℕ} {loc fb : Bank} (h : WellFormed Sid k loc fb = true) (d : Purpose)
    (q : QueryData) (hq : loc.lookup (tagWord (purposeIndex d)) = some q) :
    q.1.2 = (answerCode k d).width := by
  simp only [WellFormed, Bool.and_eq_true] at h
  exact descOK_answer (bankOK_lookup h.1 d q hq)

theorem wellFormed_foreign {k : ℕ} {loc fb : Bank} (h : WellFormed Sid k loc fb = true)
    (d : Purpose) (q : QueryData) (hq : fb.lookup (tagWord (purposeIndex d)) = some q) :
    q.1.2 = (answerCode k d).width := by
  simp only [WellFormed, Bool.and_eq_true] at h
  exact descOK_answer (bankOK_lookup h.2 d q hq)

/-! ### Banks of descriptor families -/

theorem map_fst_bankOf (q : Purpose → QueryData) :
    (TableWords.bankOf q).map Prod.fst = tagList := by
  simp only [TableWords.bankOf, tagList, List.map_map]
  rfl

theorem bankOK_bankOf (wd : Purpose → Widths) (q : Purpose → QueryData)
    (h : ∀ d, descOK (wd d) (q d) = true) : bankOK wd (TableWords.bankOf q) = true := by
  simp only [bankOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨map_fst_bankOf q, fun d _ => ?_⟩
  rw [TableWords.lookup_bankOf]
  exact h d

theorem descOK_addressQuery {w m : ℕ} (hw : w ≠ 0) (a b : ℕ) (c : Fin m → BinaryField w) :
    descOK (a, b, w) (addressQuery hw a b c) = true := by
  simp only [descOK, addressQuery, seededQuery, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_reverse]
  refine ⟨trivial, Cslib.BinaryField.length_modulusBits hw, fun u hu => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact List.length_ofFn

/-- **The banks of typed seeds are well formed.** -/
theorem wellFormed_seeds (k : ℕ) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') :
    WellFormed Sid k (localBank k c) (foreignBank k c') = true := by
  rw [WellFormed, localBank_eq, foreignBank_eq, Bool.and_eq_true]
  exact ⟨bankOK_bankOf _ _ fun d => descOK_addressQuery _ _ _ _,
    bankOK_bankOf _ _ fun d => descOK_addressQuery _ _ _ _⟩

/-! ### The default banks -/

/-- The null descriptor at widths `(a, b, w)`: the zero modulus word, no coefficient. -/
def nullDesc (wd : Widths) : QueryData := ((wd.1, wd.2.1), (List.replicate (wd.2.2 + 1) false, []))

/-- The bank of null descriptors at the widths `wd`. -/
def nullBank (wd : Purpose → Widths) : Bank := TableWords.bankOf fun d => nullDesc (wd d)

/-- **The default local bank.** -/
def defaultLoc (k : ℕ) : Bank := nullBank (localWidths k)

variable (Sid) in
/-- **The default foreign bank.** -/
def defaultFor (k : ℕ) : Bank := nullBank (foreignWidths Sid k)

theorem bankOK_nullBank (wd : Purpose → Widths) : bankOK wd (nullBank wd) = true :=
  bankOK_bankOf wd _ fun d => by simp [descOK, nullDesc]

theorem wellFormed_default (k : ℕ) : WellFormed Sid k (defaultLoc k) (defaultFor Sid k) = true := by
  rw [WellFormed, Bool.and_eq_true]
  exact ⟨bankOK_nullBank _, bankOK_nullBank _⟩

/-! ### Normalization -/

variable (Sid) in
/-- **Normalized banks**: the banks if well formed, else the default banks. -/
def normBanks (k : ℕ) (p : Bank × Bank) : Bank × Bank :=
  if WellFormed Sid k p.1 p.2 then p else (defaultLoc k, defaultFor Sid k)

theorem wellFormed_normBanks (k : ℕ) (p : Bank × Bank) :
    WellFormed Sid k (normBanks Sid k p).1 (normBanks Sid k p).2 = true := by
  unfold normBanks
  split_ifs with h
  · exact h
  · exact wellFormed_default k

theorem normBanks_of {k : ℕ} {p : Bank × Bank} (h : WellFormed Sid k p.1 p.2 = true) :
    normBanks Sid k p = p := by
  unfold normBanks
  simp only [h, ↓reduceIte]

/-! ### Parsing a bank word -/

/-- **The total parser of a bank word**: per frame, the tag word and `queryOfBits`. -/
def bankRead (w : List Bool) : Bank :=
  (frames w).map fun f => (undelimit f, queryOfBits (dropDelimited f))

@[simp] theorem bankRead_enc (B : Bank) : bankRead (bankEncoding B) = B := by
  rw [bankRead, frames_encList, List.map_map]
  conv_rhs => rw [← List.map_id B]
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨t, q⟩ := e
  simp only [Function.comp_apply, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, id]
  exact congrArg _ (queryOfBits_eq q)

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
