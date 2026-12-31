module

public import QromOT.Protocol.Sound
public import QromOT.Algebra.Profile
public import QromOT.Concrete.RowDecode
public import QromOT.Algebra.KeySwitch
public import Mathlib.Data.FinEnum
public import Mathlib.Data.List.GetD

/-!
# The protocol's parameter set

`batch169 : Params` is the six-flight, 128-transfer batch oblivious transfer of
`sections/ot-batch-protocol.tex`, built from the finished concrete modules, and
`batch169Sound : Params.Sound batch169` supplies the properties the generic proofs use. The only
hypothesis of `batch169Sound` is the honest decoding failure bound `DecBound decFail` (the paper's
`2^-68.277`), which is the field `dec_correct` of `Params.Sound` at `batch169`.

* Rows `Fin 169`, `n = 128`, checks `Fin 1989`, labels `Label = 𝔽₂²⁷²` with `π = pi0`,
  messages `𝔽₂¹²⁸`.
* Setup `Aᵢ ∈ R^{3×2}`, `D_U ∈ R²`, keys `R³`, pads `𝔽₂⁵⁷⁶`, secrets `R²`, with
  `R = ℤ_q[X]/(X⁵¹² + 1)`.
* Key coins: the coefficients of `(s, e) ∈ R² × R³` as indices `0, 1, 2` standing for `-1, 0, 1`
  (`ternVal`), each drawn from `tern` with weights `1/4, 1/2, 1/4` (`tern_apply`); with `A`
  uniform, `(A, A s + e)` has the law `KeySwitch.keyReal` (`keyReal_eq`).
* The row cipher `RowCipher.rowCt` with uniform tape and rounding coins, decoded by
  `RowDecode.dec`.
* Seeds and salts are 272-bit strings. The check expansion is 1989 words of 64 bits, read in the
  polynomial basis by `Field64.ofBits` (`checkWords`); `column` is `Separation.col pack169 point`,
  whose check bit replaces a zero multiplier by one (`CheckCode.nz`). The tweak expansion is 271
  bits, placed at bits `1, …, 271` of a label with bit `0` zero (`tweakEquiv`). The output seed is
  `(α, β) ∈ GF(2⁶⁴)²` and `outRow` is `Profile.Brow`.
* Every oracle value is written into `w = 1989 · 64` bits by an explicit injective layout
  (`layout`, `bitsOf`): ring elements as 16-bit little-endian coefficients in increasing index
  order (rows of a matrix first), bit strings bit by bit, check words word by word with bit `i`
  of word `j` at position `64 j + i`; unused high positions are zero.

The sanity facts are `honest_check`, `honest_output` (T1), `card_seed`, `card_pad`, `card_ker`,
`card_row` (T2) and the flight sizes `card_flight3`, `card_flight5`, `card_flight2`,
`card_flight6`, `card_flight1_le` (T3).
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Instance

open Finset Cslib Cslib.Probability.PMF Field64
open QromOT.BatchOT.Ring512 (q R)
open Matrix
open scoped BigOperators

/-! ### Bit layouts -/

/-- The bit string with bit `p` equal to `f p`, least significant bit first. -/
def bitsOf {w : ℕ} (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem getLsbD_bitsOf {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    (bitsOf f).getLsbD i = f i := by
  unfold bitsOf
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem bitsOf_injective {w : ℕ} : Function.Injective (bitsOf (w := w)) := by
  intro f g h
  funext i
  rw [← getLsbD_bitsOf f i, ← getLsbD_bitsOf g i, h]

/-- Digits `g x` of `b` bits each: digit `x` occupies positions `b·e(x), …, b·e(x) + b - 1`,
least significant bit first; positions from `b·n` on are zero. -/
def layout {ι : Type} {n : ℕ} (w b : ℕ) (e : ι ≃ Fin n) (g : ι → ℕ) : Fin w → Bool :=
  fun p => if h : (p : ℕ) / b < n then (g (e.symm ⟨p / b, h⟩)).testBit (p % b) else false

theorem layout_injective {ι : Type} {n w b : ℕ} (e : ι ≃ Fin n) (hb : 0 < b) (hw : n * b ≤ w)
    {g g' : ι → ℕ} (hg : ∀ x, g x < 2 ^ b) (hg' : ∀ x, g' x < 2 ^ b)
    (h : layout w b e g = layout w b e g') : g = g' := by
  funext x
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have hx := (e x).isLt
    have hp : (e x : ℕ) * b + i < w := by
      have : ((e x : ℕ) + 1) * b ≤ n * b := Nat.mul_le_mul_right _ hx
      rw [add_mul, one_mul] at this
      omega
    have hdiv : ((e x : ℕ) * b + i) / b = e x := by
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hi, add_zero]
    have hmod : ((e x : ℕ) * b + i) % b = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have hlt : ((e x : ℕ) * b + i) / b < n := by rw [hdiv]; exact hx
    have he : e.symm ⟨((e x : ℕ) * b + i) / b, hlt⟩ = x := by
      rw [Equiv.symm_apply_eq]
      first | exact Fin.ext hdiv | exact Fin.ext hdiv.symm
    have := congrFun h ⟨_, hp⟩
    simp only [layout, dif_pos hlt, he, hmod] at this
    exact this
  · have hle : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hg x) hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hg' x) hle)]

/-- An encoding of `X` by bounded digits. -/
def encodeBy {X ι : Type} {n : ℕ} (w b : ℕ) (e : ι ≃ Fin n) (g : X → ι → ℕ) (x : X) :
    BitVec w :=
  bitsOf (layout w b e (g x))

theorem encodeBy_injective {X ι : Type} {n w b : ℕ} (e : ι ≃ Fin n) (hb : 0 < b)
    (hw : n * b ≤ w) (g : X → ι → ℕ) (hbound : ∀ x i, g x i < 2 ^ b)
    (hg : Function.Injective g) : Function.Injective (encodeBy w b e g) :=
  fun _ _ h => hg (layout_injective e hb hw (hbound _) (hbound _) (bitsOf_injective h))

theorem val_lt_two_pow_16 (z : ZMod q) : z.val < 2 ^ 16 :=
  lt_of_lt_of_le (ZMod.val_lt z) (by norm_num)

theorem val_lt_two_pow_1 (z : ZMod 2) : z.val < 2 ^ 1 := ZMod.val_lt z

/-! ### The answer width and the encodings -/

/-- The answer width of the main table: the check expansion, `1989` words of `64` bits, is the
longest value (a setup matrix takes `3072 · 16`, a key `1536 · 16` bits). -/
abbrev w : ℕ := 1989 * 64

/-- Coefficient `j` of entry `(r, l)` of a setup matrix is digit `1024 r + 512 l + j`. -/
def idxRowPub : Fin 3 × Fin 2 × Fin 512 ≃ Fin (3 * (2 * 512)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- Coefficient `j` of entry `l` of a vector in `R²` is digit `512 l + j`. -/
def idx2 : Fin 2 × Fin 512 ≃ Fin (2 * 512) := finProdFinEquiv

/-- Coefficient `j` of entry `l` of a vector in `R³` is digit `512 l + j`. -/
def idx3 : Fin 3 × Fin 512 ≃ Fin (3 * 512) := finProdFinEquiv

/-- Bit `i` of check word `j` is digit `64 j + i`. -/
def idxCheck : Fin 1989 × Fin 64 ≃ Fin (1989 * 64) := finProdFinEquiv

/-- A setup matrix `Aᵢ ∈ R^{3×2}`: 16-bit little-endian coefficients, row-major. -/
def encRowPub : Matrix (Fin 3) (Fin 2) R → BitVec w :=
  encodeBy w 16 idxRowPub fun A x => ((A x.1 x.2.1).coeffs x.2.2).val

/-- The shared setup value `D_U ∈ R²`: 16-bit little-endian coefficients. -/
def encShared : (Fin 2 → R) → BitVec w :=
  encodeBy w 16 idx2 fun v x => ((v x.1).coeffs x.2).val

/-- A key in `R³`: 16-bit little-endian coefficients. -/
def encKey : (Fin 3 → R) → BitVec w :=
  encodeBy w 16 idx3 fun v x => ((v x.1).coeffs x.2).val

/-- A bit string of length `k ≤ w`, bit `i` at position `i`. -/
def encBits (k : ℕ) : (Fin k → ZMod 2) → BitVec w :=
  encodeBy w 1 (Equiv.refl _) fun v i => (v i).val

/-- A check-expansion value: `1989` words of `64` bits, bit `i` of word `j` at `64 j + i`. -/
def encCheck : (Fin 1989 → Fin 64 → ZMod 2) → BitVec w :=
  encodeBy w 1 idxCheck fun v x => (v x.1 x.2).val

/-- One bit, at position `0`. -/
def encBit (x : ZMod 2) : BitVec w := encBits 1 fun _ => x

theorem coeffs_val_injective {ι : Type} (c : ι → R) (c' : ι → R)
    (h : (fun x : ι × Fin 512 => ((c x.1).coeffs x.2).val) =
      fun x => ((c' x.1).coeffs x.2).val) : c = c' := by
  funext l
  apply Negacyclic.coeffs_injective
  funext j
  exact ZMod.val_injective _ (congrFun h (l, j))

theorem encRowPub_injective : Function.Injective encRowPub := by
  refine encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => val_lt_two_pow_16 _) ?_
  intro A A' h
  refine Matrix.ext fun r l => Negacyclic.coeffs_injective (funext fun j => ?_)
  exact ZMod.val_injective _ (congrFun h (r, l, j))

theorem encShared_injective : Function.Injective encShared :=
  encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => val_lt_two_pow_16 _)
    fun _ _ h => coeffs_val_injective _ _ h

theorem encKey_injective : Function.Injective encKey :=
  encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => val_lt_two_pow_16 _)
    fun _ _ h => coeffs_val_injective _ _ h

theorem encBits_injective (k : ℕ) (hk : k ≤ w) : Function.Injective (encBits k) := by
  refine encodeBy_injective _ (by norm_num) (by simpa using hk) _
    (fun _ _ => val_lt_two_pow_1 _) ?_
  intro v v' h
  funext i
  exact ZMod.val_injective _ (congrFun h i)

theorem encCheck_injective : Function.Injective encCheck := by
  refine encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => val_lt_two_pow_1 _) ?_
  intro v v' h
  funext j i
  exact ZMod.val_injective _ (congrFun h (j, i))

theorem encBit_injective : Function.Injective encBit := fun x y h =>
  congrFun (encBits_injective 1 (by norm_num) h) 0

/-! ### Key generation -/

/-- An index `0, 1, 2` of a `CBD₁` coefficient, from two fair bits `(b₁, b₂)`. -/
def ternIdx (b : Bool × Bool) : Fin 3 :=
  if b.1 then (if b.2 then 1 else 2) else (if b.2 then 0 else 1)

/-- The coefficient `-1, 0, 1` named by an index `0, 1, 2`. -/
def ternVal (t : Fin 3) : ZMod q := ![-1, 0, 1] t

/-- The centred binomial law `CBD₁` on the indices: the difference `b₁ - b₂` of two fair bits. -/
def tern : PMF (Fin 3) := (uniformOfFintype (Bool × Bool)).map ternIdx

theorem ternVal_ternIdx (b : Bool × Bool) : ternVal (ternIdx b) = KeySwitch.bitDiff b := by
  obtain ⟨b₁, b₂⟩ := b
  cases b₁ <;> cases b₂ <;> simp [ternIdx, ternVal, KeySwitch.bitDiff]

/-- The weights of `tern`: `1/4, 1/2, 1/4` on `-1, 0, 1`. -/
theorem tern_apply (t : Fin 3) : tern t = if t = 1 then 2⁻¹ else 4⁻¹ := by
  simp only [tern, PMF.map_apply, uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, ternIdx]
  fin_cases t <;> norm_num <;> exact KeySwitch.inv_four_add_inv_four

/-- `tern` read through `ternVal` is `KeySwitch.cbd`. -/
theorem tern_map : tern.map ternVal = KeySwitch.cbd := by
  rw [tern, PMF.map_comp, KeySwitch.cbd]
  exact KeySwitch.map_congr' _ ternVal_ternIdx

/-- The ring element with coefficient indices `c`. -/
def ternR (c : Fin 512 → Fin 3) : R := Negacyclic.ofCoeffs fun j => ternVal (c j)

/-- A vector of ring elements from coefficient indices. -/
def ternVec {k : ℕ} (c : Fin k → Fin 512 → Fin 3) : Fin k → R := fun i => ternR (c i)

/-- Independent `tern` indices for `k` ring elements. -/
def ternPi (k : ℕ) : PMF (Fin k → Fin 512 → Fin 3) := pi fun _ => pi fun _ => tern

theorem ternPi_map (k : ℕ) : (ternPi k).map ternVec = KeySwitch.cbdVec k := by
  have h1 : (pi fun _ : Fin 512 => tern).map ternR = KeySwitch.cbdR := by
    rw [KeySwitch.cbdR, ← tern_map, pi_map, PMF.map_comp]
    rfl
  rw [KeySwitch.cbdVec, ← h1, pi_map]
  rfl

/-- The key-generation coins of one row: coefficient indices of `s ∈ R²` and `e ∈ R³`. -/
abbrev KeyCoins := (Fin 2 → Fin 512 → Fin 3) × (Fin 3 → Fin 512 → Fin 3)

/-- The law of the key coins: every coefficient independently `CBD₁`. -/
def keyLaw : PMF KeyCoins := (ternPi 2).bind fun s => (ternPi 3).map fun e => (s, e)

/-- The secret `s`. -/
def secret (kc : KeyCoins) : Fin 2 → R := ternVec kc.1

/-- The public key `A s + e`. -/
def pubKey (A : Matrix (Fin 3) (Fin 2) R) (kc : KeyCoins) : Fin 3 → R :=
  A *ᵥ ternVec kc.1 + ternVec kc.2

/-- With `A` uniform, `(A, A s + e)` for coins drawn from `keyLaw` is `KeySwitch.keyReal`. -/
theorem keyLaw_map_pubKey :
    (uniformOfFintype KeySwitch.M32).bind (fun A => keyLaw.map fun kc => (A, pubKey A kc)) =
      KeySwitch.keyReal := by
  rw [KeySwitch.keyReal]
  refine KeySwitch.bind_congr' _ fun A => ?_
  rw [keyLaw, PMF.map_bind, ← ternPi_map 2, PMF.bind_map]
  refine KeySwitch.bind_congr' _ fun s => ?_
  rw [PMF.map_comp, ← ternPi_map 3, Function.comp_apply, PMF.map_comp]
  rfl

/-! ### The row cipher -/

/-- A row ciphertext `(U, V₀, V₁)`: `1024` head bins in `ℤ₃₆₀` and two tails of `281` bins in
`ℤ₈`. -/
abbrev RowCt := (Fin 2 → Fin 512 → ZMod 360) × (Fin 281 → ZMod 8) × (Fin 281 → ZMod 8)

/-- The encryption coins of one row: the tape, the head coins and the two tail coin vectors. -/
abbrev EncCoins :=
  RowCipher.Tape × (Fin 2 → Fin 512 → Fin 360) × (Fin 281 → Fin 8) × (Fin 281 → Fin 8)

/-- Two-branch encryption with shared coins, `RowCipher.rowCt`. -/
def encrypt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (P : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q) (c : EncCoins) : RowCt :=
  RowCipher.rowCt A DU (P 0) (P 1) (D 0) (D 1) (μ 0) (μ 1) c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Decryption of branch `a` with offset `D`, `RowDecode.dec`. -/
def dec (DU : Fin 2 → R) (s : Fin 2 → R) (ct : RowCt) (a : ZMod 2) (D : Fin 281 → ZMod q) :
    Label :=
  RowDecode.dec s ct.1 (if a = 0 then ct.2.1 else ct.2.2) D DU

/-- The tail coins of branch `a`. -/
def tailCoins (c : EncCoins) (a : ZMod 2) : Fin 281 → Fin 8 := if a = 0 then c.2.2.1 else c.2.2.2

/-- The arrangement is right: on branch `a`, with key `A s + e` and offset `D a`, decryption
returns `μ a` whenever `RowDecode.dec_correct` applies. -/
theorem dec_encrypt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (s : Fin 2 → R)
    (e : Fin 3 → R) (P : ZMod 2 → Fin 3 → R) (μ : ZMod 2 → Label) (D : ZMod 2 → Fin 281 → ZMod q)
    (c : EncCoins) (a : ZMod 2) (hP : P a = A *ᵥ s + e)
    (hnoise : #{k | 720 * (q : ℤ) ≤
      |RowDecode.noise A DU s e (D a) c.1 c.2.1 (tailCoins c a) k|} ≤ 1) :
    dec DU s (encrypt A DU P μ D c) a (D a) = μ a := by
  rcases zmod2_cases a with rfl | rfl
  · have ht : tailCoins c 0 = c.2.2.1 := if_pos rfl
    rw [ht] at hnoise
    have h := RowDecode.dec_correct A DU s e (P 0) hP (D 0) (μ 0) c.1 c.2.1 c.2.2.1 hnoise
    rw [dec, encrypt, RowCipher.rowCt, if_pos rfl]
    exact h
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have ht : tailCoins c 1 = c.2.2.2 := if_neg h10
    rw [ht] at hnoise
    have h := RowDecode.dec_correct A DU s e (P 1) hP (D 1) (μ 1) c.1 c.2.1 c.2.2.2 hnoise
    rw [dec, encrypt, RowCipher.rowCt, if_neg h10]
    exact h

/-! ### Check and tweak expansions -/

/-- `GF(2⁶⁴)` equality, decided classically as in `Profile`. -/
abbrev decEqF64 : DecidableEq F64 := Classical.decEq _

attribute [local instance] decEqF64

/-- A 272-bit string (salts and seeds). -/
abbrev Bits272 := Fin 272 → ZMod 2

/-- The value of the check expansion: `1989` words of `64` bits. -/
abbrev CheckVal := Fin 1989 → Fin 64 → ZMod 2

/-- The words read in the polynomial basis `1, Z, …, Z⁶³` (bit `i` is the coefficient of `Zⁱ`). -/
def checkWords : CheckVal ≃ (Fin 1989 → F64) := Equiv.piCongrRight fun _ => ofBits.toEquiv

/-- The protocol's check column `a j`: `aⱼᵀ x = Tr(nz(βⱼ) · (x₀ + x₁ tⱼ + x₂ tⱼ²))`. -/
def column (g : CheckVal) (j : Fin 1989) : Fin 169 → ZMod 2 :=
  Separation.col pack169 point (checkWords g) j

theorem column_apply (g : CheckVal) (j : Fin 1989) :
    column g j = Separation.col pack169 point (fun j => ofBits (g j)) j := rfl

/-- The column acts by the check bit with the zero-to-one replacement `CheckCode.nz`. -/
theorem dot_column (g : CheckVal) (j : Fin 1989) (x : Fin 169 → ZMod 2) :
    dot (column g j) x =
      Algebra.trace (ZMod 2) F64 (CheckCode.nz (ofBits (g j)) *
        CheckCode.evalPoly (pack169 x) (point j)) :=
  Separation.dot_col pack169 point (checkWords g) j x

/-- The tweak: bits `1, …, 271` of a label whose bit `0` is zero. -/
def tweak (g : Fin 271 → ZMod 2) : Label := Fin.cons 0 g

theorem tweak_even (g : Fin 271 → ZMod 2) : pi0 (tweak g) = 0 := rfl

/-- The tweak expansion is a bijection onto `ker π`. -/
def tweakEquiv : (Fin 271 → ZMod 2) ≃ LinearMap.ker pi0 where
  toFun g := ⟨tweak g, tweak_even g⟩
  invFun z := Fin.tail z.1
  left_inv g := Fin.tail_cons _ _
  right_inv z := by
    refine Subtype.ext ?_
    have h0 : (z : Label) 0 = 0 := LinearMap.mem_ker.1 z.2
    change (Fin.cons 0 (Fin.tail (z : Label)) : Label) = z
    rw [← h0]
    exact Fin.cons_self_tail _

/-! ### The parameter set -/

/-- The protocol's parameter set. `formatValid` is constantly true: every component of `RowCt`
is a residue type holding exactly the canonical range (`ℤ₃₆₀` head bins, `ℤ₈` tail bins), so the
range and canonical-form checks hold for every value of the type. -/
def batch169 : Params where
  Row := Fin 169
  n := 128
  Check := Fin 1989
  L := Label
  π := pi0
  M := Fin 128 → ZMod 2
  RowPub := Matrix (Fin 3) (Fin 2) R
  SharedPub := Fin 2 → R
  Key := Fin 3 → R
  Pad := Fin 576 → ZMod 2
  Secret := Fin 2 → R
  KeyCoins := KeyCoins
  keyLaw := keyLaw
  secret := secret
  pubKey := pubKey
  RowCt := RowCt
  Offset := Fin 281 → ZMod q
  EncCoins := EncCoins
  encLaw := uniformOfFintype EncCoins
  encrypt := encrypt
  dec := dec
  formatValid := fun _ => true
  Salt := Bits272
  Seed := Bits272
  OutSalt := Bits272
  CheckVal := CheckVal
  column := column
  TweakVal := Fin 271 → ZMod 2
  tweak := tweak
  tweak_even := tweak_even
  OutSeed := F64 × F64
  outRow ab := Profile.Brow ab.1 ab.2
  w := w
  wb := 416
  encRowPub := encRowPub
  encShared := encShared
  encKey := encKey
  encPad := encBits 576
  encCheck := encCheck
  encTweak := encBits 271
  encBit := encBit
  encMsg := encBits 128
  encRowPub_injective := encRowPub_injective
  encShared_injective := encShared_injective
  encKey_injective := encKey_injective
  encPad_injective := encBits_injective 576 (by norm_num)
  encCheck_injective := encCheck_injective
  encTweak_injective := encBits_injective 271 (by norm_num)
  encBit_injective := encBit_injective
  encMsg_injective := encBits_injective 128 (by norm_num)
  rowEnum := finCongr (Fintype.card_fin 169).symm
  checkCode := Cslib.Crypto.Protocols.UC.Quantum.BitCode.fin 1989 11 (by norm_num)
  saltCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 2 1 (by norm_num)).pi 272
  seedCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 2 1 (by norm_num)).pi 272
  outSaltCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 2 1 (by norm_num)).pi 272
  labCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 2 1 (by norm_num)).pi 272
  rowCtCode := (((Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 360 9 (by norm_num)).pi 512).pi 2).prod
    (((Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 8 3 (by norm_num)).pi 281).prod
      ((Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 8 3 (by norm_num)).pi 281))
  offsetCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod q 16 (by norm_num)).pi 281
  keyCode := (((Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod q 16 (by norm_num)).pi 512).transfer
    Negacyclic.coeffsEquiv).pi 3
  padCode := (Cslib.Crypto.Protocols.UC.Quantum.BitCode.zmod 2 1 (by norm_num)).pi 576

/-- The key law of `batch169`, pushed through `(A, coins) ↦ (A, pubKey A coins)` with `A`
uniform, is `KeySwitch.keyReal`. -/
theorem keyReal_eq :
    (uniformOfFintype KeySwitch.M32).bind
        (fun A => batch169.keyLaw.map fun kc => (A, batch169.pubKey A kc)) =
      KeySwitch.keyReal :=
  keyLaw_map_pubKey

/-! ### Soundness -/

/-- `Profile.Brow` is the row of `B = [I | U]`. -/
theorem outRow_eq (ab : F64 × F64) (j : Fin 128) (i : Fin 169) :
    Profile.Brow ab.1 ab.2 j i =
      OutputMap.B blk128 P41 ab.1 ab.2 (Pi.single (Profile.rows i) 1) j := by
  have h := OutputMap.dot_B blk128 P41 ab.1 ab.2 (Pi.single j 1) (Pi.single (Profile.rows i) 1)
  rw [single_dotProduct, one_mul, dotProduct_single, mul_one] at h
  exact h.symm

/-- The honest decoding failure bound at `batch169`: the field `dec_correct` of `Params.Sound`. -/
def DecBound (decFail : ℝ) : Prop :=
  ∀ (b : batch169.Row → ZMod 2) (μ : batch169.Row → ZMod 2 → batch169.L)
    (other : batch169.Row → batch169.Key),
    (𝔼 A : batch169.Row → batch169.RowPub, 𝔼 DU : batch169.SharedPub, 𝔼 D₀ : batch169.Offset,
      𝔼 D₁ : batch169.Offset,
      averagePi batch169.keyLaw fun kc => averagePi batch169.encLaw fun ec =>
        if ∃ i, batch169.dec DU (batch169.secret (kc i))
            (batch169.encrypt (A i) DU
              (fun a => if a = b i then batch169.pubKey (A i) (kc i) else other i)
              (μ i) (batch169.offset D₀ D₁) (ec i)) (b i) (batch169.offset D₀ D₁ (b i)) ≠ μ i (b i)
        then (1 : ℝ) else 0) ≤ decFail

/-- The properties of `batch169`, from `Profile`, `Field64`, `Separation` and `OutputMap`, given
the honest decoding failure bound. -/
def batch169Sound (decFail : ℝ) (hdec : DecBound decFail) : Params.Sound batch169 where
  pi_surjective := Profile.pi0_surjective
  pad_two := fun x => add_self_eq_zero_of_zmod2 (L := Fin 576 → ZMod 2) x
  tweakEquiv := tweakEquiv
  tweak_eq := fun _ => rfl
  F := F64
  checkFieldDecEq := decEqF64
  k := 3
  m := 1989
  checkEquiv := Equiv.refl _
  pack := pack169
  pack_injective := pack169_injective
  points := point
  points_injective := point_injective
  checkWords := checkWords
  column_eq := fun _ _ => rfl
  s := 41
  rowSplit := Profile.rows
  output := OutputFamily.pair blk128 P41 blk128_injective P41_surjective
  outRow_eq := fun ab j i => outRow_eq ab j i
  decFail := decFail
  dec_correct := hdec

/-! ### (T1) The honest identities -/

/-- The sender's tag for slot `π x` is computed on the receiver's label (`Profile.honest_check_col`
at `batch169`). -/
theorem honest_check {Δ : batch169.L} (hΔ : batch169.π Δ = 1) (g : batch169.CheckVal)
    (j : batch169.Check) (r : batch169.Row → batch169.L) (b : batch169.Row → ZMod 2)
    {x : batch169.L} (hx : x = mix (batch169.column g j) (eff r (fun _ => Δ) b)) :
    lam batch169.π Δ (batch169.π x) (mix (batch169.column g j) r) = x :=
  Profile.honest_check_col hΔ (checkWords g) j r b hx

/-- The sender's output label for slot `σ + u` is the receiver's label
(`Profile.honest_output_Brow` at `batch169`). -/
theorem honest_output {Δ : batch169.L} (hΔ : batch169.π Δ = 1) (ab : batch169.OutSeed)
    (j : Fin batch169.n) (r : batch169.Row → batch169.L) (b : batch169.Row → ZMod 2)
    {y : batch169.L} (hy : y = mix (batch169.outRow ab j) (eff r (fun _ => Δ) b))
    {σ u : ZMod 2} (hu : u = σ + batch169.π y) :
    lam batch169.π Δ (σ + u) (mix (batch169.outRow ab j) r) = y :=
  Profile.honest_output_Brow hΔ ab.1 ab.2 j r b hy hu

/-! ### (T2) Cardinalities

All counts go through `Nat.card`, which carries no instance, and then unfold `batch169`. -/

theorem natCard_bits (k : ℕ) : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem natCard_F64 : Nat.card F64 = 2 ^ 64 := by
  rw [Nat.card_eq_fintype_card, card_F64]

theorem card_seed : Fintype.card batch169.Seed = 2 ^ 272 := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_bits 272

theorem card_pad : Fintype.card batch169.Pad = 2 ^ 576 := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_bits 576

/-- `ker π` has `2 ^ 271` elements (stated with `Nat.card`, which needs no decidability
instance for membership in the kernel). -/
theorem card_ker : Nat.card (LinearMap.ker batch169.π) = 2 ^ 271 := by
  rw [← Profile.card_ker_pi0, Fintype.card_eq_nat_card]
  rfl

theorem card_row : Fintype.card batch169.Row = 169 := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_fin 169

/-! ### (T3) Flight sizes in bits -/

/-- Flight 3, the seed `ρ`, is `272` bits. -/
theorem card_flight3 : Fintype.card batch169.Flight3 = 2 ^ 272 := card_seed

/-- Flight 5, `(α, β, u)`, is `64 + 64 + 128 = 256` bits. -/
theorem card_flight5 : Fintype.card batch169.Flight5 = 2 ^ (64 + 64 + 128) := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card ((F64 × F64) × (Fin 128 → ZMod 2)) = _
  rw [Nat.card_prod, Nat.card_prod, natCard_F64, natCard_bits, ← pow_add, ← pow_add]

theorem natCard_bitVec (k : ℕ) : Nat.card (BitVec k) = 2 ^ k := by
  rw [Nat.card_congr (FinEnum.equiv (α := BitVec k)), Nat.card_fin]
  rfl

/-- Flight 2, the packet hash, is `416` bits. -/
theorem card_flight2 : Fintype.card batch169.Flight2 = 2 ^ 416 := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_bitVec 416

/-- Flight 6, `(ζ, Y)`, is `272 + 128 · 2 · 128 = 33040` bits. -/
theorem card_flight6 : Fintype.card batch169.Flight6 = 2 ^ (272 + 128 * 2 * 128) := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (Bits272 × (Fin 128 → ZMod 2 → (Fin 128 → ZMod 2))) = _
  rw [Nat.card_prod, natCard_bits, Nat.card_fun, Nat.card_fun, natCard_bits, Nat.card_zmod,
    Nat.card_fin, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]

theorem natCard_R_le : Nat.card R ≤ 2 ^ (16 * 512) := by
  rw [Nat.card_eq_fintype_card, Ring512.card_R, pow_mul]
  exact Nat.pow_le_pow_left (show q ≤ 2 ^ 16 by norm_num) 512

theorem natCard_key_le : Nat.card (Fin 3 → R) ≤ 2 ^ (1536 * 16) := by
  rw [Nat.card_fun, Nat.card_fin, show 1536 * 16 = 16 * 512 * 3 by norm_num, pow_mul]
  exact Nat.pow_le_pow_left natCard_R_le 3

theorem natCard_pads : Nat.card (ZMod 2 → Fin 576 → ZMod 2) = 2 ^ (2 * 576) := by
  rw [Nat.card_fun, natCard_bits, Nat.card_zmod, ← pow_mul, Nat.mul_comm]

theorem natCard_flight1 :
    Nat.card batch169.Flight1 = (Nat.card (Fin 3 → R) * 2 ^ (2 * 576)) ^ 169 := by
  change Nat.card (Fin 169 → (Fin 3 → R) × (ZMod 2 → Fin 576 → ZMod 2)) = _
  rw [Nat.card_fun, Nat.card_prod, natCard_pads, Nat.card_fin]

/-- The bound, with symbolic exponents so that no large power is ever evaluated. -/
theorem pow_mul_pow_le {x a b n : ℕ} (hx : x ≤ 2 ^ a) : (x * 2 ^ b) ^ n ≤ 2 ^ (n * (a + b)) :=
  calc (x * 2 ^ b) ^ n ≤ (2 ^ a * 2 ^ b) ^ n :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hx) _
    _ = 2 ^ (n * (a + b)) := by rw [← pow_add, ← pow_mul, Nat.mul_comm]

theorem flight1_bound :
    (Nat.card (Fin 3 → R) * 2 ^ (2 * 576)) ^ 169 ≤ 2 ^ (169 * (1536 * 16 + 2 * 576)) :=
  pow_mul_pow_le natCard_key_le

/-- Flight 1, a key in `R³` (16-bit coefficients) and two pads per row, fits in
`169 · (1536 · 16 + 2 · 576)` bits. -/
theorem card_flight1_le :
    Fintype.card batch169.Flight1 ≤ 2 ^ (169 * (1536 * 16 + 2 * 576)) := by
  rw [Fintype.card_eq_nat_card, natCard_flight1]
  exact flight1_bound

end QromOT.BatchOT.Instance
