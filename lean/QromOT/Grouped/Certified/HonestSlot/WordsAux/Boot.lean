import QromOT.Grouped.Certified.HonestSlot.Certificate

/-! # X5w (boot): the `boot` field computes the least irreducible moduli

The `boot` field of `HonestWords` asks that `(k, w) ↦ stateEnc Sid k (bootState Sid k w)` be uniform
polynomial time. Every state word starts with the static word `staticEnc k (toStatic st)`, the index
word of a table view; its local descriptor bank carries, for every purpose `d`, the modulus word
`Cslib.BinaryField.modulusBits (fieldWidth k d)` of the explicit binary field (the least irreducible
binary polynomial of that degree), whatever the seed (`addressQuery`). Hence (**`boot_modulus`**)
the `boot` field yields a uniform polynomial-time construction of these moduli from unary `k`, as
X4w's `static_modulus` for the `static` field of `TableWords`. No such construction is known, so
`boot` is not provable as stated.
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
open FS.Growing HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-- **The `boot` field computes the least irreducible moduli.** -/
theorem boot_modulus
    (h : ComputableInPolyTime (fun x : ℕ × List Bool => stateEnc Sid x.1 (bootState Sid x.1 x.2))
      (encProd encUnary encBits) encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits := by
  have h0 : ComputableInPolyTime (fun k : ℕ => stateEnc Sid k (bootState Sid k [])) encUnary
      encBits :=
    h.comp' (g := fun k : ℕ => (k, ([] : List Bool))) (id'.prod (const []))
  have h1 : ComputableInPolyTime (fun k : ℕ => (toStatic (bootState Sid k [])).view) encUnary
      (TableView.enc Sid) :=
    (ComputableInPolyTime.undelimit.comp h0).of_enc_eq fun k => by
      change _ = Cslib.Encoding.undelimit (stateEnc Sid k (bootState Sid k []))
      exact (parts_stateEnc k (bootState Sid k [])).1.symm
  have hb : ComputableInPolyTime
      (fun k : ℕ => (TableView.data (toStatic (bootState Sid k [])).view).2.1)
      encUnary TableWords.bankEnc :=
    (TableView.data_ppt.comp h1).snd'.fst'
  have hq := optionGetDWithInput (listLookup_with hb (const (tagWord (purposeIndex d))))
    (const TableWords.nullQuery)
  refine hq.snd'.fst'.of_enc_eq fun k => ?_
  change _ = encBits ((((TableWords.bankOf (TableWords.localQuery k
    (toStatic (bootState Sid k [])).m (toStatic (bootState Sid k [])).seed)).lookup
    (tagWord (purposeIndex d))).getD TableWords.nullQuery).2.1)
  rw [TableWords.lookup_bankOf]
  rfl

/-- The `boot` field of `HonestWords` computes the least irreducible moduli. -/
theorem HonestWords.modulus {fake : Bool} (H : HonestWords Sid fake) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits :=
  boot_modulus H.boot d

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
