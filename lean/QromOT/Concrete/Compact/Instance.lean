module

public import QromOT.Concrete.Compact.Cipher
public import QromOT.Concrete.Instance

/-!
# Native batch parameters for the 647,525-byte profile

The matrix, quantizers, key sampler, and transmitted types are fixed. The parameters
take the binary encoder and the post-decryption decoder as functions so that security
statements which hold for all choices of these functions can be stated once.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Soft169

open Cslib Matrix Cslib.Probability.PMF Field64
open Cslib.Crypto.Protocols.UC.Quantum (BitCode)
open QromOT.BatchOT.Soft169.Ring (q R)
open Instance (encodeBy encodeBy_injective idxRowPub idx2 idx3 w encBits encBit encCheck
  encBits_injective encCheck_injective encBit_injective Bits272 CheckVal column tweak tweak_even)

abbrev Word := Fin 317 → ZMod 2
abbrev RowCt := (Fin 2 → Fin 512 → ZMod 130) × (Fin 317 → ZMod 6) × (Fin 317 → ZMod 6)
abbrev EncCoins := Cipher.Tape × (Fin 2 → Fin 512 → Fin 130) × Cipher.Cv × Cipher.Cv
abbrev KeyCoins := (Fin 2 → Fin 512 → Fin 11) × (Fin 3 → Fin 512 → Fin 11)

/-- A uniform symbol gives 1 with probability 1/11, -1 with probability 1/11 and
zero with probability 9/11. Independent symbols are used for every coefficient. -/
def symbol (a : Fin 11) : ZMod q := if a = 0 then -1 else if a = 1 then 1 else 0

theorem symbol_counts :
    (Finset.univ.filter fun a => symbol a = -1).card = 1 ∧
    (Finset.univ.filter fun a => symbol a = 1).card = 1 ∧
    (Finset.univ.filter fun a => symbol a = 0).card = 9 := by decide +kernel

def short {m : ℕ} (coins : Fin m → Fin 512 → Fin 11) : Fin m → R :=
  fun i => Negacyclic.ofCoeffs (symbol ∘ coins i)

def secret (kc : KeyCoins) : Fin 2 → R := short kc.1

def encrypt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (c : EncCoins) : RowCt :=
  Cipher.rowCt A DU (k 0) (k 1) (D 0) (D 1) (μ 0) (μ 1) c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Decrypted observations as integers modulo 390q. This is exactly the clearing of
denominators lcm(130,6)=390 in qV/6 − D − sᵀ(qU/130 − DU). -/
def wScaled (DU s : Fin 2 → R) (ct : RowCt) (a : ZMod 2) (D : Fin 317 → ZMod q) :
    Fin 317 → ℤ := fun j =>
  let v := if a = 0 then ct.2.1 else ct.2.2
  let head := fun i h => 3 * (q : ℤ) * ((ct.1 i h).val : ℤ) - 390 * (((DU i).coeffs h).val : ℤ)
  (65 * (q : ℤ) * ((v j).val : ℤ) - 390 * ((D j).val : ℤ) -
    innerPoly (fun i h => ((s i).coeffs h).valMinAbs) head (Fin.castLE (by decide) j)) %
      (390 * (q : ℤ))

/-- A setup matrix `Aᵢ ∈ R^{3×2}`: 16-bit little-endian coefficients, row-major. -/
def encRowPub : Matrix (Fin 3) (Fin 2) R → BitVec w :=
  encodeBy w 16 idxRowPub fun A x => ((A x.1 x.2.1).coeffs x.2.2).val

/-- The shared setup value `D_U ∈ R²`: 16-bit little-endian coefficients. -/
def encShared : (Fin 2 → R) → BitVec w :=
  encodeBy w 16 idx2 fun v x => ((v x.1).coeffs x.2).val

/-- A key in `R³`: 16-bit little-endian coefficients. -/
def encKey : (Fin 3 → R) → BitVec w :=
  encodeBy w 16 idx3 fun v x => ((v x.1).coeffs x.2).val

theorem coeffs_val_injective {ι : Type} (c : ι → R) (c' : ι → R)
    (h : (fun x : ι × Fin 512 => ((c x.1).coeffs x.2).val) =
      fun x => ((c' x.1).coeffs x.2).val) : c = c' := by
  funext l
  apply Negacyclic.coeffs_injective
  funext j
  exact ZMod.val_injective _ (congrFun h (l, j))

theorem encRowPub_injective : Function.Injective encRowPub := by
  refine encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => lt_trans (ZMod.val_lt _) (by decide : q < 2^16)) ?_
  intro A A' h
  refine Matrix.ext fun r l => Negacyclic.coeffs_injective (funext fun j => ?_)
  exact ZMod.val_injective _ (congrFun h (r, l, j))

theorem encShared_injective : Function.Injective encShared :=
  encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => lt_trans (ZMod.val_lt _) (by decide : q < 2^16))
    fun _ _ h => coeffs_val_injective _ _ h

theorem encKey_injective : Function.Injective encKey :=
  encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ => lt_trans (ZMod.val_lt _) (by decide : q < 2^16))
    fun _ _ h => coeffs_val_injective _ _ h

/-- The code of a row ciphertext on the packet wire: the head bins in 8 binary digits, the tail
bins in 3 (the layout `CtC` of the compact decoder's input, `Decoder/CostWScaled.lean`). -/
def rowCtCode : BitCode RowCt :=
  (((BitCode.zmod 130 8 (by norm_num)).pi 512).pi 2).prod
    (((BitCode.zmod 6 3 (by norm_num)).pi 317).prod ((BitCode.zmod 6 3 (by norm_num)).pi 317))

def batchWith (encode : Label → Word) (decode : (Fin 317 → ℤ) → Label) : Params where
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
  keyLaw := uniformOfFintype KeyCoins
  secret := secret
  pubKey A kc := A *ᵥ secret kc + short kc.2
  RowCt := RowCt
  Offset := Fin 317 → ZMod q
  EncCoins := EncCoins
  encLaw := uniformOfFintype EncCoins
  encrypt A DU k μ := encrypt A DU k (encode ∘ μ)
  dec DU s ct a D := decode (wScaled DU s ct a D)
  formatValid := fun _ => true
  Salt := Bits272
  Seed := Bits272
  OutSalt := Bits272
  CheckVal := CheckVal
  column := column
  TweakVal := Fin 271 → ZMod 2
  tweak := Instance.tweak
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
  checkCode := BitCode.fin 1989 11 (by norm_num)
  saltCode := (BitCode.zmod 2 1 (by norm_num)).pi 272
  seedCode := (BitCode.zmod 2 1 (by norm_num)).pi 272
  outSaltCode := (BitCode.zmod 2 1 (by norm_num)).pi 272
  labCode := (BitCode.zmod 2 1 (by norm_num)).pi 272
  rowCtCode := rowCtCode
  offsetCode := (BitCode.zmod q 16 (by norm_num)).pi 317
  keyCode := (((BitCode.zmod q 16 (by norm_num)).pi 512).transfer Negacyclic.coeffsEquiv).pi 3
  padCode := (BitCode.zmod 2 1 (by norm_num)).pi 576

section NonemptyInstances

variable {encode : Label → Word} {decode : (Fin 317 → ℤ) → Label}


instance : Nonempty (batchWith encode decode).RowPub := ⟨(0 : Matrix (Fin 3) (Fin 2) R)⟩
instance : Nonempty (batchWith encode decode).Seed := ⟨(0 : Bits272)⟩
instance : Nonempty (batchWith encode decode).OutSeed := ⟨((0 : F64),(0 : F64))⟩
instance : Nonempty {Δ : (batchWith encode decode).L // (batchWith encode decode).π Δ = 1} := ⟨⟨(Fin.cons 1 0 : Label), rfl⟩⟩
instance : Nonempty (batchWith encode decode).Salt := ⟨(0 : Bits272)⟩
instance : Nonempty (batchWith encode decode).Offset := ⟨(0 : Fin 317 → ZMod q)⟩
instance : Nonempty (batchWith encode decode).OutSalt := ⟨(0 : Bits272)⟩
instance : Nonempty (batchWith encode decode).EncCoins := inferInstanceAs (Nonempty EncCoins)
instance : Nonempty (batchWith encode decode).KeyCoins := inferInstanceAs (Nonempty KeyCoins)

/-- Each sampler in the compact main oracle has an inhabited output type. -/
theorem out_nonempty : ∀ d : Dom, Nonempty ((batchWith encode decode).Out d)
  | .setupRow => ⟨(0 : Matrix (Fin 3) (Fin 2) R)⟩
  | .setupShared => ⟨(0 : Fin 2 → R)⟩
  | .addrH => ⟨(0 : Fin 576 → ZMod 2)⟩
  | .addrF => ⟨(0 : Fin 3 → R)⟩
  | .checkExp => ⟨(0 : Fin 1989 → Fin 64 → ZMod 2)⟩
  | .tweakExp => ⟨(0 : Fin 271 → ZMod 2)⟩
  | .bit => ⟨(0 : ZMod 2)⟩
  | .out => ⟨(0 : Fin 128 → ZMod 2)⟩

instance : Nonempty (batchWith encode decode).Table := ⟨fun a => (out_nonempty (encode := encode) (decode := decode) a.1).some⟩

end NonemptyInstances
end QromOT.BatchOT.Soft169
