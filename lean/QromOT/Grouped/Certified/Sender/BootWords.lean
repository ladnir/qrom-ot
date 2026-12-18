import QromOT.Grouped.Certified.Sender.CertificateAux.Words

/-! # X4b: the `boot` field of `SenderWords` is not provable as stated

The `boot` field asks for `fun (k, w) => stateEnc Sid k (bootFrom Sid k w)` in uniform polynomial
time. **Every** state word carries, in its static part, the descriptor banks of the local seed,
and every descriptor (`localQuery k m c d = addressQuery …`, i.e. `seededQuery`) carries the
modulus word `Cslib.BinaryField.modulusBits (fieldWidth k d)`: the *least* irreducible binary
polynomial of degree `fieldWidth k d`. These moduli are not read from the input word (the tape
holds only the seed coefficients); `staticEnc` computes them from `k`.

* `stateEnc_modulus`: for **any** family of states `g k : SenderState Sid k` whose state words are
  uniform polynomial time in unary `k`, the moduli are uniform polynomial time in unary `k`
  (projections: `undelimit`, the local bank, lookup of the tag of `d`, the modulus component).
* `boot_modulus`: hence the `boot` field (at the input word `[]`) yields a deterministic
  polynomial-time construction of the least irreducible binary polynomial of degree
  `fieldWidth k d` from unary `k`, exactly like X4w's `static_modulus`. No such construction is
  known (cslib's `computableInPolyTime_leastIrreducibleCode` is polynomial in the unary search
  bound `2 ^ (w + 1)`).

The obstruction does not depend on `bootFrom`: it holds for every total boot function into
`SenderState Sid k`, because `stateEnc` itself derives the moduli from `k`. A fix must change what
the state word carries (moduli as input/advice words stored unvalidated, as in the binary
`Efficiency/Sampling/Lookup.lean`), not the boot.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits undelimit undelimit_delimit_append)
open FS.Growing SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-- The static word is the first frame of the state word. -/
theorem undelimit_stateEnc (k : ℕ) (st : SenderState Sid k) :
    undelimit (stateEnc Sid k st) = staticEnc Sid k (toStatic st) := by
  rw [stateEnc_apply, wordsEnc, Cslib.Encoding.encProd_apply, encBits_apply,
    undelimit_delimit_append]
  rfl

/-- **Every uniform family of state words computes the least irreducible moduli.** -/
theorem stateEnc_modulus (g : (k : ℕ) → SenderState Sid k)
    (h : ComputableInPolyTime (fun k => stateEnc Sid k (g k)) encUnary encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits := by
  have h1 : ComputableInPolyTime (fun k : ℕ => (toStatic (g k)).view) encUnary
      (TableView.enc Sid) :=
    (ComputableInPolyTime.undelimit.comp h).of_enc_eq fun k => by
      rw [Function.comp_apply, undelimit_stateEnc]
      rfl
  have hb : ComputableInPolyTime (fun k : ℕ => (TableView.data (toStatic (g k)).view).2.1)
      encUnary TableWords.bankEnc :=
    (TableView.data_ppt.comp h1).snd'.fst'
  have hq := optionGetDWithInput (listLookup_with hb (const (tagWord (purposeIndex d))))
    (const TableWords.nullQuery)
  refine hq.snd'.fst'.of_enc_eq fun k => ?_
  change _ = encBits ((((TableWords.bankOf (TableWords.localQuery k (g k).m (g k).seed)).lookup
    (tagWord (purposeIndex d))).getD TableWords.nullQuery).2.1)
  rw [TableWords.lookup_bankOf]
  rfl

/-- **The `boot` field computes the least irreducible moduli** (X4w's `static_modulus` for the
boot): a proof of the field, at the input word `[]`, is a uniform polynomial-time construction of
the least irreducible binary polynomial of degree `fieldWidth k d` from unary `k`. -/
theorem boot_modulus
    (h : ComputableInPolyTime (fun x : ℕ × List Bool => stateEnc Sid x.1 (bootFrom Sid x.1 x.2))
      (encProd encUnary encBits) encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits :=
  stateEnc_modulus (fun k => bootFrom Sid k []) (h.comp' (g := fun k : ℕ => (k, ([] : List Bool)))
    (id'.prod (const []))) d

/-- The `boot` field of `SenderWords` computes the least irreducible moduli. -/
theorem SenderWords.modulus (W : SenderWords Sid) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary
      encBits :=
  boot_modulus W.boot d

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
