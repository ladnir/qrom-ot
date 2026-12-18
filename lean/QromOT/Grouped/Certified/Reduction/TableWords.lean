import QromOT.Grouped.Certified.Reduction.TableWordsAux.Pair
import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Words

/-! # X4w: the table-word facts shared by the slot certificates

The honest-slot `TableWords Sid` (X5m2) and the sender `SenderWords Sid` (X4m2) share the
table-word field `pair`.

* **`pair`** is proved, slot-independently: `entryPair_words` (`TableWordsAux/Pair.lean`), in the
  common namespace `Certified`, so both slots fill the field with `entryPair_words`. Both slots
  state it with the same constants (`FourWay.setupEntry`, `Certified.TableWords.entryPair`).

* **The static normalization** is no longer a hypothesis on the honest side (audit 4, fix (b)).
  Before the fix the static word was the index word of a table view built from typed seeds, and
  its default carried the modulus words `Cslib.BinaryField.modulusBits (fieldWidth k d)` (the least
  irreducible binary polynomials), so a polynomial-time normalization would have computed them
  uniformly from unary `k` (the former `static_modulus`). Now the honest state stores the
  descriptor banks as plain words, well formed at `k` (`Gate.WellFormed`); decoding reparses them
  (`Gate.bankRead`) and normalizes them (`Gate.normBanks`, default banks with zero modulus words),
  so the normalization is polynomial time without hypothesis (`static_norm_ppt`). The true modulus
  words reach the machine only through its side word (`HonestSlotMachine.sideWord`).

`tableWords_honest` is the honest `TableWords Sid`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits)

variable {Sid : Type} [Global.Session Sid]

/-- **The honest `TableWords`** (`pair` is `entryPair_words`). -/
theorem tableWords_honest : TableWords Sid := tableWords Sid

/-- **Static words normalize in uniform polynomial time** (no hypothesis; fix (b)). -/
theorem staticNorm_ppt :
    ComputableInPolyTime (fun x : ℕ × List Bool => staticNorm Sid x.1 x.2)
      (encProd encUnary encBits) encBits :=
  static_norm_ppt

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
