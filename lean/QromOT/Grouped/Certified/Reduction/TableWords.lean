import QromOT.Grouped.Certified.Reduction.TableWordsAux.Pair
import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Words

/-! # X4w: the table-word facts shared by the slot certificates

The honest-slot `TableWords Sid` (X5m2) and the sender `SenderWords Sid` (X4m2) have the same
two table-word fields, `pair` and `static`.

* **`pair`** is proved, slot-independently: `entryPair_words` (`TableWordsAux/Pair.lean`), in the
  common namespace `Certified`, so both slots fill the field with `entryPair_words`. Both slots
  state it with the same constants (`FourWay.setupEntry`, `Certified.TableWords.entryPair`).

* **`static` is not provable as stated** (`static_modulus`). The static word of the default boot
  data `staticDefault k` is the index word of a table view with empty seeds; its descriptor
  banks still carry, for every purpose `d`, the modulus word
  `Cslib.BinaryField.modulusBits (fieldWidth k d)`: the coefficient list of the *least*
  irreducible binary polynomial of degree `fieldWidth k d` (`leastIrreducibleCode (2 ^ (w + 1)) w`).
  `staticNorm k []` is that default word (`staticNorm_nil`), so a polynomial-time `staticNorm`
  yields, by projections, a uniform polynomial-time construction of the least irreducible binary
  polynomial of degree `fieldWidth k d` from unary `k` (`static_modulus`). The only certificate
  for `modulusBits` (cslib's `computableInPolyTime_leastIrreducibleCode`) is polynomial in the
  unary *search bound* `2 ^ (w + 1)`; a deterministic polynomial-time construction of the least
  irreducible polynomial is not known. (The binary development avoids exactly this:
  `Efficiency/Sampling/Lookup.lean` holds the modulus and coefficients as ordinary, unvalidated
  input words.) The same holds verbatim for `SenderCert.staticNorm` (identical definitions).

`tableWords_of_static` gives the honest `TableWords Sid` from any proof of the `static` field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits)
open FS.Growing

variable {Sid : Type} [Global.Session Sid]

/-- **The honest `TableWords`** from a proof of its `static` field (`pair` is `entryPair_words`). -/
theorem tableWords_of_static
    (h : ComputableInPolyTime (fun x : ℕ × List Bool => staticNorm Sid x.1 x.2)
      (encProd encUnary encBits) encBits) : TableWords Sid :=
  ⟨entryPair_words, h⟩

/-! ### The obstruction to `static` -/

theorem staticEnc_ne_nil (k : ℕ) (s : Static Sid k) : staticEnc Sid k s ≠ [] := by
  intro h
  have hl := congrArg List.length h
  change (TableView.dataEnc (TableView.data s.view)).length = 0 at hl
  rw [length_encProd] at hl
  omega

/-- The empty word is no static word: it normalizes to the default static word. -/
theorem staticNorm_nil (k : ℕ) : staticNorm Sid k [] = staticEnc Sid k (staticDefault Sid k) := by
  have hn : ¬ ∃ s, staticEnc Sid k s = [] := fun ⟨s, hs⟩ => staticEnc_ne_nil k s hs
  simp only [staticNorm, staticDecode, Function.partialInv, hn, ↓reduceDIte]
  rfl

/-- **`static` computes the least irreducible moduli.** If static words normalize in uniform
polynomial time, then for every purpose `d` the modulus word of the explicit binary field of
degree `fieldWidth k d` (the least irreducible binary polynomial of that degree) is uniform
polynomial time in unary `k`. -/
theorem static_modulus
    (h : ComputableInPolyTime (fun x : ℕ × List Bool => staticNorm Sid x.1 x.2)
      (encProd encUnary encBits) encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits := by
  have h0 : ComputableInPolyTime (fun k : ℕ => staticNorm Sid k []) encUnary encBits :=
    h.comp' (g := fun k : ℕ => (k, ([] : List Bool))) (id'.prod (const []))
  have h1 : ComputableInPolyTime (fun k : ℕ => (staticDefault Sid k).view) encUnary
      (TableView.enc Sid) :=
    h0.of_enc_eq fun k => by rw [encBits_apply, staticNorm_nil]; rfl
  have hb : ComputableInPolyTime (fun k : ℕ => (TableView.data (staticDefault Sid k).view).2.1)
      encUnary TableWords.bankEnc :=
    (TableView.data_ppt.comp h1).snd'.fst'
  have hq := optionGetDWithInput (listLookup_with hb (const (tagWord (purposeIndex d))))
    (const TableWords.nullQuery)
  refine hq.snd'.fst'.of_enc_eq fun k => ?_
  change _ = encBits ((((TableWords.bankOf (TableWords.localQuery k 0 (staticDefault Sid k).seed)).lookup
    (tagWord (purposeIndex d))).getD TableWords.nullQuery).2.1)
  rw [TableWords.lookup_bankOf]
  rfl

/-- The `static` field of `TableWords` computes the least irreducible moduli. -/
theorem TableWords.modulus (W : TableWords Sid) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits :=
  static_modulus W.static d

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
