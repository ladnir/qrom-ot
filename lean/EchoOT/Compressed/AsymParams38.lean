import EchoOT.Compressed.GaussianTape42
import EchoOT.Compressed.AsymShape38

/-! # Shape of the growing row encryption and the four-round protocol -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open Asym
def width (k : ℕ) := 10 + 4 * Nat.clog 2 (n k + 1)
def samples (k : ℕ) := (n k + 1) * width k + 4 * (k+1)
def keySize (k : ℕ) := samples k * width k
def aSize (k : ℕ) := n k * keySize k
def kcSize (k : ℕ) := n k * width k + samples k * Gaussian42.tape k
def ecSize (k : ℕ) := 2 * label k * samples k
def vSize (k : ℕ) := label k * width k
def uSize (k : ℕ) := 2 * n k * vSize k
abbrev Head (k : ℕ) := Bits (uSize k)
abbrev Tail (k : ℕ) := Bits (vSize k)
abbrev CT (k : ℕ) := Head k × Tail k × Tail k
def ctCode (k : ℕ) := (bitsCode (uSize k)).prod ((bitsCode (vSize k)).prod (bitsCode (vSize k)))
def checkCode (k : ℕ) := BitCode.fin (checks k) (Nat.clog 2 (checks k))
    (Nat.le_pow_clog Nat.one_lt_two _)
def answers (k : ℕ) := aSize k + keySize k + n k + checks k * Check.size (rows k) (checks k) +
    tail k + 1
def proj (k : ℕ) : Bits (label k) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (⟨0,Nat.succ_pos _⟩ : Fin (label k))
structure Row where
  pub : ∀ k, Bits (aSize k) → Bits (kcSize k) → Bits (keySize k)
  head : ∀ k, Bits (aSize k) → Bits (ecSize k) → Head k
  body : ∀ k, ZMod 2 → Bits (keySize k) → Bits (label k) → Bits (ecSize k) → Tail k
  dec : ∀ k, Bits (kcSize k) → CT k → ZMod 2 → Bits (label k)

def params (R : Row) (k : ℕ) : Params where
  Row := Fin (rows k)
  n := n k
  Check := Fin (checks k)
  L := Bits (label k)
  π := proj k
  M := Bits (n k)
  RowPub := Bits (aSize k)
  SharedPub := Bits 0
  Key := Bits (keySize k)
  Pad := Bits (n k)
  Secret := Bits (kcSize k)
  KeyCoins := Bits (kcSize k)
  keyLaw := Probability.PMF.uniformOfFintype _
  secret := id
  pubKey := R.pub k
  RowCt := CT k
  Offset := Bits 0
  EncCoins := Bits (ecSize k)
  encLaw := Probability.PMF.uniformOfFintype _
  encrypt A _ K l _ e := (R.head k A e,R.body k 0 (K 0) (l 0) e,R.body k 1 (K 1) (l 1) e)
  dec _ s c b _ := R.dec k s c b
  formatValid _ := true
  Salt := Bits (2*k)
  Seed := Bits (digest k)
  OutSalt := Bits (n k)
  CheckVal := Check.Seed (rows k) (checks k)
  column := column k
  TweakVal := Bits (tail k)
  tweak := tweak k
  tweak_even := by intro g; exact Fin.cons_zero (α := fun _ : Fin (tail k + 1) => ZMod 2) 0 g
  OutSeed := Matrix.Seed (n k) k
  outRow := outRow k
  w := answers k
  wb := digest k
  encRowPub := extend (bitsCode (aSize k)) _
  encShared := extend (bitsCode 0) _
  encKey := extend (bitsCode (keySize k)) _
  encPad := extend (bitsCode (n k)) _
  encCheck := extend (gridCode (checks k) (Check.size (rows k) (checks k))) _
  encTweak := extend (bitsCode (tail k)) _
  encBit := extend bitCode _
  encMsg := extend (bitsCode (n k)) _
  encRowPub_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encShared_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encKey_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encPad_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encCheck_injective := extend_inj _ _ (by unfold answers gridCode; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encTweak_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encBit_injective := extend_inj _ _ (by change 1 ≤ answers k; unfold answers; omega)
  encMsg_injective := extend_inj _ _ (by unfold answers; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  rowEnum := finCongr (Fintype.card_fin _).symm
  keyCode := bitsCode (keySize k)
  padCode := bitsCode (n k)
  seedCode := bitsCode (digest k)
  saltCode := bitsCode (2*k)
  checkCode := checkCode k
  labCode := bitsCode (label k)
  outSaltCode := bitsCode (n k)
  rowCtCode := ctCode k
  offsetCode := bitsCode 0
end EchoOT.BatchOT.FS.Growing38
