import QromOT.Grouped.Certified.Seeded.ForeignPoly
import QromOT.Grouped.Certified.Codes.WireFields
import QromOT.Grouped.Certified.Codes.Address

/-! # Fixed-width codes for the draws of the sender column test

Every code here is a `BitCode` (injective, with decoder) built from `bitsCode`, `pi`, `prod` and
`transfer`, so its words have a fixed width and can be sliced by position:

* `dpiFin`, `dpi`: dependent tuples over `Fin t` and over the twelve purposes (`purposeIndex`
  order), the blocks side by side;
* `subtypeCode`: a subtype in the code of the ambient type;
* `fieldCode w`: an element of `BinaryField w` by its power-basis bits (`BinaryField.equivBits`);
* `seedCode k m`, `foreignSeedCode Sid k m`: the local and foreign polynomial seeds of `m`
  coefficients per purpose (`m * Σ_d fieldWidth k d`, resp. `foreignWidth`, bits);
* `senderCode k`, `receiverCode k`, `columnsCode k`, `coinsCode k`, `masksCode k`: the coins of
  both parties, the hybrid columns, the key coins and the masks of `shape k`, with the widths of
  `Seeded.senderBits`, `Seeded.receiverBits` and the summands of `Seeded.drawBits`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.TapeCode
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open FS.Seeded FS.Growing Seeded

/-! ## Generic codes -/

/-- Dependent tuples over `Fin t`: the blocks of the components in index order. -/
def dpiFin : (t : ℕ) → {F : Fin t → Type} → ((i : Fin t) → BitCode (F i)) →
    BitCode ((i : Fin t) → F i)
  | 0, _, _ => BitCode.unit.transfer (Equiv.ofUnique _ _)
  | t + 1, F, A => ((A 0).prod (dpiFin t fun i => A i.succ)).transfer (Fin.consEquiv F).symm

theorem dpiFin_width : (t : ℕ) → {F : Fin t → Type} → (A : (i : Fin t) → BitCode (F i)) →
    (dpiFin t A).width = ∑ i, (A i).width
  | 0, _, _ => rfl
  | t + 1, F, A => by
    rw [Fin.sum_univ_succ, ← dpiFin_width t (fun i => A i.succ)]
    rfl

/-- Dependent tuples over the purposes, in the order of `purposeIndex`. -/
def dpi {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) : BitCode ((d : Purpose) → F d) :=
  (dpiFin 12 fun i => A (purposeIndex.symm i)).transfer (Equiv.piCongrLeft' F purposeIndex)

theorem dpi_width {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) :
    (dpi A).width = ∑ d, (A d).width := by
  rw [dpi, BitCode.transfer_width, dpiFin_width]
  exact Equiv.sum_comp purposeIndex.symm (fun d => (A d).width)

/-- A subtype in the code of the ambient type. -/
def subtypeCode {X : Type} (A : BitCode X) (p : X → Prop) [DecidablePred p] :
    BitCode {x // p x} where
  width := A.width
  enc := ⟨fun x => A.enc x.1, fun x y h => Subtype.ext (A.enc.injective h)⟩
  dec b := (A.dec b).bind fun x => if h : p x then some ⟨x, h⟩ else none
  dec_enc x := by simp [A.dec_enc, x.2]
  enc_dec b x h := by
    rcases hA : A.dec b with _ | y
    · simp [hA] at h
    · simp only [hA, Option.bind_some] at h
      split_ifs at h with hp
      · simp only [Option.some_inj] at h
        subst h
        exact A.enc_dec _ _ hA

@[simp] theorem subtypeCode_width {X : Type} (A : BitCode X) (p : X → Prop) [DecidablePred p] :
    (subtypeCode A p).width = A.width := rfl

/-! ## Seeds -/

/-- An element of `BinaryField w` by its `w` power-basis bits. -/
def fieldCode {w : ℕ} (hw : w ≠ 0) : BitCode (BinaryField w) :=
  (BitCode.bits w).transfer (BinaryField.equivBits hw).toEquiv

/-- The seed of one binary-field polynomial hash with one component and `m` coefficients. -/
def coefCode {w : ℕ} (hw : w ≠ 0) (m : ℕ) : BitCode (Unit → Fin m → BinaryField w) :=
  ((fieldCode hw).pi m).transfer (Equiv.funUnique Unit _)

theorem coefCode_width {w : ℕ} (hw : w ≠ 0) (m : ℕ) : (coefCode hw m).width = m * w := rfl

/-- **The local seed code**: `m` coefficients for every purpose. -/
def seedCode (k m : ℕ) : BitCode (Seed (polyHashes k) m) :=
  dpi (F := fun d => Unit → Fin m → BinaryField (fieldWidth k d))
    fun d => coefCode (fieldWidth_ne k d) m

theorem seedCode_width (k m : ℕ) : (seedCode k m).width = m * ∑ d, fieldWidth k d := by
  rw [seedCode, dpi_width, Finset.mul_sum]
  rfl

variable (Sid : Type) [Global.Session Sid]

/-- **The foreign seed code**: `m` coefficients for every purpose. -/
def foreignSeedCode (k m : ℕ) : BitCode (ForeignSeed (polyForeign Sid k) m) :=
  dpi (F := fun d => Unit → Fin m → BinaryField (foreignWidth Sid k d))
    fun d => coefCode (foreignWidth_ne k d) m

theorem foreignSeedCode_width (k m : ℕ) :
    (foreignSeedCode Sid k m).width = m * ∑ d, foreignWidth Sid k d := by
  rw [foreignSeedCode, dpi_width, Finset.mul_sum]
  rfl

/-! ## The polynomial draws -/

variable (k : ℕ)

/-- The hybrid columns `S.A → S.G → P.Key`. -/
def columnsCode : BitCode ((shape k).A → Switch.Column (shape k)) :=
  Wire.branches ((bitsCode (keySize k)).pi (n k))

/-- The key coins `S.A → S.G → P.KeyCoins`. -/
def coinsCode : BitCode ((shape k).A → Switch.Coin (shape k)) :=
  Wire.branches ((bitsCode (kcSize k)).pi (n k))

/-- The masks `S.G × S.A → P.Pad`, group-major. -/
def masksCode : BitCode (shape k).Masks :=
  ((Wire.branches (bitsCode (n k * 2))).pi (n k)).transfer (Equiv.curry _ _ _)

/-- The fields of the sender coins, in declaration order. -/
abbrev SenderFields :=
  ((batch k).Row → (batch k).L) × {δ : (batch k).L // (batch k).π δ = 1} × (batch k).Salt ×
    (ZMod 2 → (batch k).Offset) × ((shape k).G → (shape k).H → (batch k).EncCoins) ×
    ((shape k).G → (shape k).A → (shape k).codec.Random) × (batch k).OutSalt

def senderEquiv : (shape k).Sender ≃ SenderFields k where
  toFun s := (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The sender coins.** -/
def senderCode : BitCode (shape k).Sender :=
  (((bitsCode (label k)).pi (rawRows k)).prod
    ((subtypeCode (bitsCode (label k)) fun δ => (batch k).π δ = 1).prod
    ((bitsCode (2 * k)).prod
    (((bitsCode 0).pi 2).prod
    ((((bitsCode (ecSize k)).pi 2).pi (n k)).prod
    (((Wire.branches (bitsCode (label k))).pi (n k)).prod
    (bitsCode (n k)))))))).transfer (senderEquiv k)

/-- The fields of the receiver coins, in declaration order. -/
abbrev ReceiverFields :=
  ((shape k).G → (shape k).A) × ((shape k).G → (batch k).KeyCoins) × ((shape k).G → (batch k).Pad) ×
    ((shape k).G → (batch k).Pad) × (batch k).OutSeed

def receiverEquiv : (shape k).Receiver ≃ ReceiverFields k where
  toFun r := (r.choice, r.key, r.z, r.l, r.matrix)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The receiver coins.** -/
def receiverCode : BitCode (shape k).Receiver :=
  (((bitsCode 2).pi (n k)).prod
    (((bitsCode (kcSize k)).pi (n k)).prod
    (((bitsCode (n k * 2)).pi (n k)).prod
    (((bitsCode (n k * 2)).pi (n k)).prod
    (gridCode (n k) (n k)))))).transfer (receiverEquiv k)

theorem columnsCode_width : (columnsCode k).width = 4 * (n k * keySize k) := by
  simp [columnsCode, Wire.branches_width, bitsCode, bitCode]

theorem coinsCode_width : (coinsCode k).width = 4 * (n k * kcSize k) := by
  simp [coinsCode, Wire.branches_width, bitsCode, bitCode]

theorem masksCode_width : (masksCode k).width = 8 * (n k * n k) := by
  simp [masksCode, Wire.branches_width, bitsCode, bitCode]
  ring

theorem firstCode_width : (Wire.first k).width = n k * (keySize k + 4 * n k) := by
  have h : (batch k).keyCode.width = keySize k := Nat.mul_one _
  simp only [Wire.first, Wire.packet, BitCode.pi_width, BitCode.prod_width, h, gridCode,
    bitsCode, bitCode, BitCode.zmod_width]
  ring

theorem senderCode_width : (senderCode k).width = senderBits k := by
  simp [senderCode, senderBits, Wire.branches_width, bitsCode, bitCode]
  ring

theorem receiverCode_width : (receiverCode k).width = receiverBits k := by
  simp [receiverCode, receiverBits, gridCode, bitsCode, bitCode]
  ring

end QromOT.BatchOT.Grouped.Lattice.Certified.TapeCode
