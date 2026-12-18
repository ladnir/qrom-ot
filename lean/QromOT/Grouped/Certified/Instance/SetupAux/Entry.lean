import QromOT.Grouped.Certified.Codes.Encoding
import QromOT.Grouped.Certified.Codes.SimEntry
import QromOT.Grouped.Certified.Instance.SetupAux.Words

/-! # W3: the entry code of programming batches

A programming batch `Writes (shape k).Value` carries entries `⟨x, v⟩` and no session: the
session written is the one of the authenticated origin (`ProgrammableRO.program`). The
presentation `setupPort` takes no session argument, so the address field of an entry word is
written in a fixed *format session*: the unit type with the zero-width code (`formatSession`).

`setupEntry k ⟨x, v⟩` is therefore `Wire.entryOf (encoding k) () ⟨x, v⟩` at `Sid := Unit`
(`setupEntry_eq_entryOf`): the address bits of `((), x)` (purpose tag, input code, zero padding;
no session bits) followed by the answer bits of `v`, `address.width + width` bits in all.
It is uniformly validated by `setupEntry_valid` (`entryValid` at the format session).

For a general target session the natural W2b code `Wire.entryOf (encoding k) s` is uniformly
validated by `entryOf_valid s` (from `encoding_entryValid`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open Turing.MultiTapeTM

/-- The session format of programmed entries: the unit type with the zero-width code. -/
abbrev formatSession : Global.Session Unit where
  toFintype := inferInstance
  wire := BitCode.unit

/-- **The word of a programmed entry** `(x, v)`: the address word of `x` in the format
session followed by the answer word of `v`. -/
def setupEntry (k : ℕ) : Wire.Entry k ↪ List Bool :=
  @entryWord Unit formatSession k ()

/-- Uniform validation of entry words. -/
theorem setupEntry_valid : SetupWords.EntryValidation setupEntry :=
  @entryValid Unit formatSession ()

/-- The entry code of `encoding` for the target session `s` is the W2b code `Wire.entryOf`. -/
theorem entryWord_eq_entryOf {Sid : Type} [Global.Session Sid] (k : ℕ) (s : Sid) (p : Wire.Entry k) :
    entryWord Sid k s p = Wire.entryOf (encoding (Sid := Sid) k) s p :=
  entryWord_eq k s p

/-- **The setup entry code is the W2b code** `Wire.entryOf` of `encoding` in the format session. -/
theorem setupEntry_eq_entryOf (k : ℕ) :
    setupEntry k = @Wire.entryOf Unit k (@encoding Unit formatSession k) () :=
  Function.Embedding.ext fun p => @entryWord_eq_entryOf Unit formatSession k () p

theorem setupEntry_length (k : ℕ) (p : Wire.Entry k) :
    (setupEntry k p).length =
      (@encoding Unit formatSession k).address.width + (@encoding Unit formatSession k).width := by
  rw [setupEntry_eq_entryOf]
  exact Wire.entryOf_length _ _ _

/-- Uniform validation of the W2b entry code `Wire.entryOf (encoding k) s` for any target. -/
theorem entryOf_valid {Sid : Type} [Global.Session Sid] (s : Sid) :
    SetupWords.EntryValidation (fun k => Wire.entryOf (encoding (Sid := Sid) k) s) := by
  have h : (fun k => Wire.entryOf (encoding (Sid := Sid) k) s) = fun k => entryWord Sid k s :=
    funext fun k => Function.Embedding.ext fun p => (entryWord_eq_entryOf k s p).symm
  rw [h]
  exact entryValid s

end QromOT.BatchOT.Grouped.Lattice.FourWay
