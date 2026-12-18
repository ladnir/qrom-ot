import QromOT.Grouped.Certified.Seeded.Honest
import QromOT.Grouped.Certified.Seeded.SenderDegree
import QromOT.Grouped.LatticeGlobal

/-! # The seeded honest tests of the growing four-way instance

`honestTest k E sid Y ρ fake` (the two entries of `keyTests k … ∅`, fed the challenge by
`wordTest`) is reproduced exactly, for every challenge, by one polynomial per purpose of degree
`degree k Q = 2 * Q + 220 * k + 388` (`degree_eq`, polynomial by `degree_poly`): the same family
as the sender tests.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice FS.Growing

variable (k : ℕ) {Sid W Ref : Type} [DecidableEq Sid] [Fintype Sid]
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (E : (shape k).Encoding Sid) (sid : Sid)

/-- **The honest key tests of `shape k` on the seeded table**, for every challenge. -/
theorem honestTest_poly (h : Hashes (shape k)) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (fake : Bool)
    (C : Switch.Challenge (shape k)) :
    seededTest (table h (k := degree k Q)) (key k) (E.honestView sid (enc k) (key k) Y ρ fake) ∅
        ((shape k).bits.symm 0) C =
      honestTest k E sid Y ρ fake C :=
  honest_poly E sid (enc k) (key k) h Y ρ hq fake ∅ _ C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
