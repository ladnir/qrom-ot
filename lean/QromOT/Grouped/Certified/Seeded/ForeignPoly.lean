import QromOT.Grouped.Certified.Seeded.Foreign
import QromOT.Grouped.Certified.Seeded.ForeignAux.Draws
import QromOT.Grouped.Certified.Seeded.SenderDegree
import QromOT.Grouped.Certified.Codes.Answer
import QromOT.Grouped.LatticeSound
import QromOT.Efficiency.Oracle.Hash.Banks
import QromOT.Efficiency.Oracle.Hash.QueryAddress

/-! # Explicit binary-field hashes for the growing four-way instance

The binary development's efficient family (`CertifiedHash.Coordinates.hash`,
`Efficiency/Oracle/Hash/{Binary,Horner,Coherent,QueryAddress,Banks}.lean`) is one polynomial over
`GF(2^w)` per purpose, with an injective address code into `w` bits and a *bijective* answer code
onto a prefix of `w` bits. For `shape k` both codes exist per purpose (`Codes/AddressInput.lean`,
`Codes/Answer.lean`; every answer code is full, `answer_full`), so:

* `coords k d`: the coordinates of purpose `d` (input code `inputCode k d`, answer code
  `answerCode k d`), field width `fieldWidth k d = max 1 (max |input| |answer|)`, polynomial time
  in unary (`fieldWidth_ppt`).
* `polyHashes k : Hashes (shape k)` (local table) and `polyForeign k : ForeignHashes (shape k) Sid`
  (foreign table, the session code `Session.wire` prepended to the input,
  `Coordinates.withSession`).
* `fools_poly`, `foreign_fools_poly`: `m` coefficients fool every function of `m` entries.
* `seed_card`, `foreignSeed_card`: a seed of `m` coefficients is `m * Σ_d fieldWidth` uniform
  bits (resp. with the foreign widths).
* `seedBits_poly`, `foreignSeedBits_poly`: for a polynomially bounded caller budget, the seeds of
  the sender test (degrees `degree k Q` and `2 * Q`) have polynomially many bits. With
  `drawBits_poly` (`ForeignAux/Draws.lean`) every draw of the seeded test is polynomial.
* `polyHashes_eval`, `polyForeign_eval`: the hash at `x` is the answer decoding of
  `queryReply (addressQuery …)` at the code word of `x`, i.e. the evaluation of the polynomial by
  `CertifiedHash.queryEval`, which is polynomial time (`CertifiedHash.polyTime_queryEval`) with a
  clean coherent XOR circuit family (`CertifiedHash.exists_cleanQuery`,
  `CertifiedHash.addressQuery_bounds`). The modulus word `modulusBits w` (`w + 1` bits) is the
  only advice.
* **`sender_poly_shape`**: the corrupt-sender column test of `shape k` with both tables seeded by
  these hashes, of degree `degree k Q = 2 * Q + 220 * k + 388` (local, `degree_eq`) and `2 * Q`
  (foreign), equals the uniform-table test, for every fixed challenge.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open FS.Seeded FS.Growing Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

/-- The coordinates of purpose `d` of `shape k`: the input code and the (full) answer code. -/
def coords (k : ℕ) (d : Purpose) : Coordinates ((shape k).Input d) ((shape k).Answer d) where
  addressWidth := (inputCode k d).width
  replyWidth := (answerCode k d).width
  address := (inputCode k d).enc
  reply := (Equiv.ofBijective _ ⟨(answerCode k d).enc.injective, answer_full k d⟩).symm

/-- The field width of purpose `d`. -/
abbrev fieldWidth (k : ℕ) (d : Purpose) : ℕ := (coords k d).fieldWidth

theorem fieldWidth_eq (k : ℕ) (d : Purpose) :
    fieldWidth k d = max 1 (max (inputCode k d).width (answerCode k d).width) := rfl

theorem fieldWidth_ne (k : ℕ) (d : Purpose) : fieldWidth k d ≠ 0 := by
  rw [fieldWidth_eq]; omega

theorem fieldWidth_ppt (d : Purpose) :
    ComputableInPolyTime (fun k => fieldWidth k d) encUnary encUnary := by
  simp only [fieldWidth_eq]
  exact unary_max.comp ((const 1).prod (unary_max.comp ((inputWidth d).prod (answerWidth d))))

theorem fieldWidth_poly (d : Purpose) : PolynomiallyBounded fun k => fieldWidth k d :=
  ppt_bound (fieldWidth_ppt d)

/-- **The explicit local hashes**: one binary-field polynomial per purpose. -/
def polyHashes (k : ℕ) : Hashes (shape k) := fun d => (coords k d).hash

variable {Sid : Type} [Global.Session Sid]

/-- The coordinates of purpose `d` of the foreign table: the session code, then the input code. -/
def foreignCoords (k : ℕ) (d : Purpose) : Coordinates (Sid × (shape k).Input d) ((shape k).Answer d) :=
  (coords k d).withSession Global.Session.wire.enc

/-- The field width of purpose `d` of the foreign table. -/
abbrev foreignWidth (Sid : Type) [Global.Session Sid] (k : ℕ) (d : Purpose) : ℕ :=
  (foreignCoords (Sid := Sid) k d).fieldWidth

theorem foreignWidth_eq (k : ℕ) (d : Purpose) :
    foreignWidth Sid k d = max 1 (max (Global.Session.wire (Sid := Sid).width +
      (inputCode k d).width) (answerCode k d).width) := rfl

theorem foreignWidth_ne (k : ℕ) (d : Purpose) : foreignWidth Sid k d ≠ 0 := by
  rw [foreignWidth_eq]; omega

theorem foreignWidth_ppt (d : Purpose) :
    ComputableInPolyTime (fun k => foreignWidth Sid k d) encUnary encUnary := by
  simp only [foreignWidth_eq]
  exact unary_max.comp ((const 1).prod
    (unary_max.comp ((unary_add' (const _) (inputWidth d)).prod (answerWidth d))))

theorem foreignWidth_poly (d : Purpose) : PolynomiallyBounded fun k => foreignWidth Sid k d :=
  ppt_bound (foreignWidth_ppt d)

variable (Sid) in
/-- **The explicit foreign hashes**: one binary-field polynomial per purpose, on the session code
followed by the input code. -/
def polyForeign (k : ℕ) : ForeignHashes (shape k) Sid := fun d => (foreignCoords k d).hash

/-! ### Fooling -/

/-- **The explicit local family with `m` coefficients fools every function of `m` entries.** -/
theorem fools_poly (k m : ℕ) : FoolsLocal (Val := (shape k).Value) m (table (polyHashes k) (k := m)) :=
  fools _ m

/-- **The explicit foreign family with `m` coefficients fools every function of `m` entries.** -/
theorem foreign_fools_poly [DecidableEq Sid] (k m : ℕ) :
    FoolsLocal (Val := fun p : Sid × (shape k).Address => (shape k).Value p.2) m
      (foreignTable (polyForeign Sid k) (k := m)) :=
  foreign_fools _ m

/-! ### Seed sizes -/

theorem card_binaryField {w : ℕ} (hw : w ≠ 0) [Fintype (BinaryField w)] :
    Fintype.card (BinaryField w) = 2 ^ w := by
  rw [Fintype.card_congr (BinaryField.equivBits hw).toEquiv]
  simp

/-- A local seed of `m` coefficients is `m * Σ_d fieldWidth k d` uniform bits. -/
theorem seed_card (k m : ℕ) :
    Fintype.card (Seed (polyHashes k) m) = 2 ^ (m * ∑ d, fieldWidth k d) := by
  rw [Fintype.card_pi, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun d _ => ?_
  change Fintype.card (Unit → Fin m → BinaryField (fieldWidth k d)) = _
  rw [Fintype.card_fun, Fintype.card_fun, card_binaryField (fieldWidth_ne k d)]
  simp [← pow_mul, mul_comm]

/-- A foreign seed of `m` coefficients is `m * Σ_d foreignWidth Sid k d` uniform bits. -/
theorem foreignSeed_card (k m : ℕ) :
    Fintype.card (ForeignSeed (polyForeign Sid k) m) = 2 ^ (m * ∑ d, foreignWidth Sid k d) := by
  rw [Fintype.card_pi, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun d _ => ?_
  change Fintype.card (Unit → Fin m → BinaryField (foreignWidth Sid k d)) = _
  rw [Fintype.card_fun, Fintype.card_fun, card_binaryField (foreignWidth_ne k d)]
  simp [← pow_mul, mul_comm]

private theorem poly_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i, PolynomiallyBounded (f i)) : PolynomiallyBounded fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolynomiallyBounded.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- **The local seed of the sender test has polynomially many bits** for a polynomial budget. -/
theorem seedBits_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => degree k (q k) * ∑ d, fieldWidth k d :=
  (degree_poly hq).mul (poly_sum _ _ fieldWidth_poly)

variable (Sid) in
/-- **The foreign seed of the sender test has polynomially many bits** for a polynomial budget. -/
theorem foreignSeedBits_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => 2 * q k * ∑ d, foreignWidth Sid k d :=
  ((PolynomiallyBounded.const 2).mul hq).mul (poly_sum _ _ foreignWidth_poly)

/-! ### Evaluation -/

/-- **The local hash is the polynomial evaluation of the binary query data** at the input's code
word, decoded by the answer code (`CertifiedHash.addressQuery_hash`). -/
theorem polyHashes_eval (k m : ℕ) (d : Purpose) (c : (polyHashes k d).Seed m)
    (x : (shape k).Input d) :
    (polyHashes k d).hash c x = (coords k d).reply
      (queryReply (addressQuery (fieldWidth_ne k d) (inputCode k d).width
        (answerCode k d).width (c ())) ((inputCode k d).enc x)) := by
  have hc : c = fun _ => c () := funext fun i => by cases i; rfl
  rw [hc]
  exact (addressQuery_hash _ _ _ _ _ _ _).symm

/-- **The foreign hash is the polynomial evaluation of the binary query data** at the code word
of the session followed by the input. -/
theorem polyForeign_eval (k m : ℕ) (d : Purpose) (c : (polyForeign Sid k d).Seed m)
    (t : Sid) (x : (shape k).Input d) :
    (polyForeign Sid k d).hash c (t, x) = (coords k d).reply
      (queryReply (addressQuery (foreignWidth_ne (Sid := Sid) k d)
        (Global.Session.wire (Sid := Sid).width + (inputCode k d).width)
        (answerCode k d).width (c ()))
        (pairWord Global.Session.wire.enc (inputCode k d).enc (t, x))) := by
  have hc : c = fun _ => c () := funext fun i => by cases i; rfl
  rw [hc]
  exact (addressQuery_hash _ _ _ _ _ _ _).symm

/-! ### The sender column test of the growing instance -/

/-- **Seeded sender column test of `shape k`, all tables, explicit hashes.** For every fixed
challenge, the local table from `polyHashes k` with `degree k Q = 2 * Q + 220 * k + 388`
coefficients per purpose and the foreign table from `polyForeign Sid k` with `2 * Q` coefficients
give exactly the law of the uniform-table column test. -/
theorem sender_poly_shape (k : ℕ) [DecidableEq Sid] (E : (shape k).Encoding Sid) (sid : Sid)
    {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid {0} Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (C : Switch.Challenge (shape k)) :
    seededTest (table (polyHashes k) (k := degree k Q)) (key k)
        (seededView E sid (enc k) (key k) (foreignTable (polyForeign Sid k) (k := 2 * Q)) Y ρ b)
        A a C =
      Switch.test (key k) (E.senderView sid (enc k) (key k) Y ρ b) A a C :=
  sender_poly_all E sid (enc k) (key k) (polyHashes k) (polyForeign Sid k) Y ρ ok hq b A a C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
