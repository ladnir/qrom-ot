import QromOT.Grouped.Certified.Codes.SimIdeal

/-! # W2b: the natural entry code of a four-way encoding

An entry `⟨x, v⟩` is written as the address code of `(target, x)` followed by the answer
code of `v`, in `E.address.width + E.width` bits: the bit layout of one public gate of
`E.read`, and the binary `CertifiedSetupWords.entryBits` layout. This is one admissible
choice of `entry` for `rawIdeal`/`routedIdeal`; the setup-port owner may use it for
`program` requests so that both ports share one entry format.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global

variable {Sid : Type} {k : ℕ}

/-- Fixed-width entry bits: address of `(target, x)`, then the answer code of `v`. -/
def entryBits (E : (shape k).Encoding Sid) (target : Sid) :
    Entry k ↪ (Fin (E.address.width + E.width) → Bool) where
  toFun p := Fin.append (E.address.enc (target, p.1)) (E.answer p.1 p.2)
  inj' := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Fin.append (E.address.enc (target, x)) (E.answer x v) =
      Fin.append (E.address.enc (target, y)) (E.answer y w) at h
    have hk := congrArg BitCode.leftBits h
    simp only [BitCode.leftBits_append] at hk
    have hxy := (Prod.mk.inj (E.address.enc.injective hk)).2
    subst hxy
    have hv := congrArg BitCode.rightBits h
    simp only [BitCode.rightBits_append] at hv
    rw [(E.answer x).injective hv]

/-- The entry word: `entryBits` as a bit list. -/
def entryOf (E : (shape k).Encoding Sid) (target : Sid) : Entry k ↪ List Bool :=
  (entryBits E target).trans (CertifiedSetupWords.wireWord _)

theorem entryOf_length (E : (shape k).Encoding Sid) (target : Sid) (p : Entry k) :
    (entryOf E target p).length = E.address.width + E.width :=
  List.length_ofFn

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
