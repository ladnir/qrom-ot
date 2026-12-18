import QromOT.Grouped.Certified.Reduction.Gate.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # X4g3 (lengths): the encoded gate parameter is polynomial

The public parameter `gateParam k sid c c' l l'` of the clean gate family is encoded by
`gateEncoding` (unary `k`, the target session word, two layers of a twelve-entry polynomial bank
and overlay rows). One width bounds every field of every purpose:

* `gateWidth Sid k = (addressCode Sid k).width + answerSize k + 1` bounds the session word,
  the tag words, every input width (also with the session word prepended), every answer width and
  every field width (`fieldWidth`, `foreignWidth`);
* a bank entry is `(tagWord i, addressQuery …)`, of length at most `entryCap w m` by
  `CertifiedHash.addressQuery_encoding_length` (`m` coefficients);
* an overlay row is an address word and a padded answer word, of length at most `3 * w`.

**`gateParam_length`**: `(gateEncoding (gateParam k sid c c' l l')).length ≤
gateCap Sid k m m' l.length l'.length`, an explicit expression, monotone in the seed degrees and
the overlay sizes (`gateCap_mono`) and polynomial in `k` when they are (`gateCap_poly`).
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
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords
open Turing.MultiTapeTM
open FS.Seeded FS.Growing

/-! ### The caps -/

/-- One width bounding every field of the gate parameter. -/
def gateWidth (Sid : Type) [Session Sid] (k : ℕ) : ℕ :=
  (addressCode Sid k).width + answerSize k + 1

/-- A bank entry (tag word, query descriptor with `m` coefficients) of width at most `w`. -/
def entryCap (w m : ℕ) : ℕ := 10 * w + 7 + m * (2 * w + 1)

/-- A bank of twelve entries. -/
def bankCap (w m : ℕ) : ℕ := 12 * (2 * entryCap w m + 1)

/-- `n` overlay rows. -/
def rowsCap (w n : ℕ) : ℕ := n * (6 * w + 1)

/-- One layer: a bank with `m` coefficients per entry and `n` overlay rows. -/
def layerCap (w m n : ℕ) : ℕ := 2 * bankCap w m + 1 + rowsCap w n

/-- **The cap of the encoded gate parameter**: security parameter `k`, local and foreign seed
degrees `m`, `m'`, local and foreign overlay sizes `n`, `n'`. -/
def gateCap (Sid : Type) [Session Sid] (k m m' n n' : ℕ) : ℕ :=
  2 * (2 * k + 1 + gateWidth Sid k) + 1 +
    (2 * layerCap (gateWidth Sid k) m n + 1 + layerCap (gateWidth Sid k) m' n')

/-! ### Width facts -/

variable {Sid : Type} [Session Sid]

theorem sessionWidth_le (k : ℕ) : (Session.wire (Sid := Sid)).width ≤ gateWidth Sid k := by
  rw [gateWidth, addressCode_width]; omega

theorem tagWidth_le (k : ℕ) : BitCode.tagWidth 12 ≤ gateWidth Sid k := by
  rw [gateWidth, addressCode_width]; omega

theorem inputWidth_le (k : ℕ) (d : Purpose) :
    (Session.wire (Sid := Sid)).width + (inputCode k d).width ≤ gateWidth Sid k := by
  have := le_inputMax k d
  rw [gateWidth, addressCode_width]; omega

theorem answerWidth_le (k : ℕ) (d : Purpose) : (answerCode k d).width ≤ gateWidth Sid k := by
  have := answer_fit k d
  rw [gateWidth]; omega

theorem fieldWidth_le (k : ℕ) (d : Purpose) : fieldWidth k d ≤ gateWidth Sid k := by
  have h1 := inputWidth_le (Sid := Sid) k d
  have h2 := answerWidth_le (Sid := Sid) k d
  rw [fieldWidth_eq]
  have : 1 ≤ gateWidth Sid k := by rw [gateWidth]; omega
  omega

theorem foreignWidth_le (k : ℕ) (d : Purpose) : foreignWidth Sid k d ≤ gateWidth Sid k := by
  have h1 := inputWidth_le (Sid := Sid) k d
  have h2 := answerWidth_le (Sid := Sid) k d
  rw [foreignWidth_eq]
  have : 1 ≤ gateWidth Sid k := by rw [gateWidth]; omega
  omega

theorem gateWidth_poly (Sid : Type) [Session Sid] : PolynomiallyBounded (gateWidth Sid) := by
  unfold gateWidth
  exact ((address_poly Sid).add answerSize_poly).add (PolynomiallyBounded.const 1)

/-! ### Banks and rows -/

/-- A descriptor with input width `a`, answer width `b`, field width `f` and `m` coefficients,
all widths at most `w`, fits a bank entry. -/
theorem entry_length {w m f a b : ℕ} (hf : f ≠ 0) (c : Fin m → Cslib.BinaryField f)
    (t : List Bool) (ht : t.length ≤ w) (hfw : f ≤ w) (ha : a ≤ w) (hb : b ≤ w) :
    (encProd encBits queryEncoding (t, addressQuery hf a b c)).length ≤ entryCap w m := by
  rw [length_encProd, encBits_apply, addressQuery_encoding_length]
  dsimp only
  have h := Nat.mul_le_mul_left m (show 2 * f + 1 ≤ 2 * w + 1 by omega)
  unfold entryCap
  omega

theorem localBank_length (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) :
    (bankEncoding (localBank k c)).length ≤ bankCap (gateWidth Sid k) m := by
  have h := length_encList_le (encProd encBits queryEncoding) (localBank k c)
    (b := entryCap (gateWidth Sid k) m) ?_
  · rwa [localBank, List.length_ofFn] at h
  intro e he
  rw [localBank, List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  have hi := inputWidth_le (Sid := Sid) k (purposeIndex.symm i)
  exact entry_length _ _ _ ((length_tagWord i).trans_le (tagWidth_le k))
    (fieldWidth_le k _) (by omega) (answerWidth_le k _)

theorem foreignBank_length (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) :
    (bankEncoding (foreignBank k c)).length ≤ bankCap (gateWidth Sid k) m := by
  have h := length_encList_le (encProd encBits queryEncoding) (foreignBank k c)
    (b := entryCap (gateWidth Sid k) m) ?_
  · rwa [foreignBank, List.length_ofFn] at h
  intro e he
  rw [foreignBank, List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  exact entry_length _ _ _ ((length_tagWord i).trans_le (tagWidth_le k))
    (foreignWidth_le k _) (inputWidth_le k _) (answerWidth_le k _)

theorem entryRow_length (k : ℕ) (p : Sid × (shape k).Address) (v : (shape k).Value p.2) :
    (encProd encBits encBits (entryRow k p v)).length ≤ 3 * gateWidth Sid k := by
  rw [length_encProd, encBits_apply, encBits_apply, entryRow]
  dsimp only
  rw [length_word, List.length_ofFn, gateWidth]
  omega

theorem localRows_length (k : ℕ) (sid : Sid) (l : List (Entry k)) :
    (rowsEncoding (localRows k sid l)).length ≤ rowsCap (gateWidth Sid k) l.length := by
  have h := length_encList_le (encProd encBits encBits) (localRows k sid l)
    (b := 3 * gateWidth Sid k) ?_
  · rw [show (localRows k sid l).length = l.length from List.length_map _] at h
    unfold rowsCap
    rwa [show 6 * gateWidth Sid k + 1 = 2 * (3 * gateWidth Sid k) + 1 by omega]
  intro e he
  rw [localRows, List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  exact entryRow_length k _ _

theorem foreignRows_length (k : ℕ) (l : List (ForeignEntry Sid k)) :
    (rowsEncoding (foreignRows k l)).length ≤ rowsCap (gateWidth Sid k) l.length := by
  have h := length_encList_le (encProd encBits encBits) (foreignRows k l)
    (b := 3 * gateWidth Sid k) ?_
  · rw [show (foreignRows k l).length = l.length from List.length_map _] at h
    unfold rowsCap
    rwa [show 6 * gateWidth Sid k + 1 = 2 * (3 * gateWidth Sid k) + 1 by omega]
  intro e he
  rw [foreignRows, List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  exact entryRow_length k _ _

/-! ### The encoded parameter -/

/-- **The encoded gate parameter is bounded by the cap.** -/
theorem gateParam_length (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (l : List (Entry k))
    (l' : List (ForeignEntry Sid k)) :
    (gateEncoding (gateParam k sid c c' l l')).length ≤ gateCap Sid k m m' l.length l'.length := by
  have h1 := localBank_length (Sid := Sid) k c
  have h2 := foreignBank_length k c'
  have h3 := localRows_length k sid l
  have h4 := foreignRows_length k l'
  have h5 : (word (Session.wire (Sid := Sid)) sid).length ≤ gateWidth Sid k :=
    (length_word _ _).trans_le (sessionWidth_le k)
  simp only [gateParam, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  unfold gateCap layerCap
  omega

/-! ### Monotonicity and polynomial growth -/

theorem entryCap_mono {w m m₂ : ℕ} (h : m ≤ m₂) : entryCap w m ≤ entryCap w m₂ := by
  unfold entryCap
  have := Nat.mul_le_mul_right (2 * w + 1) h
  omega

theorem layerCap_mono {w m m₂ n n₂ : ℕ} (hm : m ≤ m₂) (hn : n ≤ n₂) :
    layerCap w m n ≤ layerCap w m₂ n₂ := by
  unfold layerCap bankCap rowsCap
  have := entryCap_mono (w := w) hm
  have := Nat.mul_le_mul_right (6 * w + 1) hn
  omega

/-- **The cap is monotone** in the seed degrees and the overlay sizes. -/
theorem gateCap_mono {k m m₂ m' m₂' n n₂ n' n₂' : ℕ} (hm : m ≤ m₂) (hm' : m' ≤ m₂')
    (hn : n ≤ n₂) (hn' : n' ≤ n₂') :
    gateCap Sid k m m' n n' ≤ gateCap Sid k m₂ m₂' n₂ n₂' := by
  unfold gateCap
  have := layerCap_mono (w := gateWidth Sid k) hm hn
  have := layerCap_mono (w := gateWidth Sid k) hm' hn'
  omega

variable (Sid) in
/-- **The cap is polynomial** in the security parameter when the seed degrees and the overlay
sizes are. -/
theorem gateCap_poly {m m' n n' : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (hm' : PolynomiallyBounded m') (hn : PolynomiallyBounded n) (hn' : PolynomiallyBounded n') :
    PolynomiallyBounded fun k => gateCap Sid k (m k) (m' k) (n k) (n' k) := by
  have hw := gateWidth_poly Sid
  unfold gateCap layerCap bankCap rowsCap entryCap
  fun_prop

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
