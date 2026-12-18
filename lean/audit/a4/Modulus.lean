import QromOT.Grouped.Certified.Sender.Certificate

/-! Audit 4: every state word of the sender machine contains the least irreducible moduli, so
`boot` (and any uniform family of state words) computes them from unary `k`.
A `normalize` variant timed out at `whnf` twice and was removed; see FOUR-WAY-AUDIT4.md 1.1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits undelimit)
open FS.Growing SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-- Any uniform polynomial-time family of sender state words yields the moduli. -/
theorem state_modulus (f : ∀ k, SenderState Sid k)
    (h : ComputableInPolyTime (fun k => stateEnc Sid k (f k)) encUnary encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits := by
  have h1 : ComputableInPolyTime (fun k : ℕ => (toStatic (f k)).view) encUnary
      (TableView.enc Sid) :=
    (ComputableInPolyTime.undelimit.comp h).of_enc_eq fun k => by
      simp only [Function.comp, stateEnc_apply, stateWords, wordsEnc, Cslib.Encoding.encProd_apply,
        encBits_apply, Cslib.Encoding.undelimit_delimit_append]
      rfl
  have hb : ComputableInPolyTime (fun k : ℕ => (TableView.data (toStatic (f k)).view).2.1)
      encUnary TableWords.bankEnc :=
    (TableView.data_ppt.comp h1).snd'.fst'
  have hq := optionGetDWithInput (listLookup_with hb (const (tagWord (purposeIndex d))))
    (const TableWords.nullQuery)
  refine hq.snd'.fst'.of_enc_eq fun k => ?_
  change _ = encBits ((((TableWords.bankOf (TableWords.localQuery k (f k).m (f k).seed)).lookup
    (tagWord (purposeIndex d))).getD TableWords.nullQuery).2.1)
  rw [TableWords.lookup_bankOf]
  rfl

/-- The `boot` field computes the moduli. -/
theorem boot_modulus (W : SenderWords Sid) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits :=
  state_modulus (fun k => bootFrom Sid k []) (W.boot.comp' (g := fun k : ℕ => (k, ([] : List Bool)))
    (id'.prod (const []))) d

example (k : ℕ) : (senderCodec Sid k).enc = stateEnc Sid k := rfl
example (k : ℕ) : (senderCodec Sid k).decode = stateDecode Sid k := rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert.state_modulus
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert.boot_modulus
