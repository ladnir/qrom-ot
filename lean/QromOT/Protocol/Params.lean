module

public import QromOT.Algebra.Label
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Init.Data.BitVec.Lemmas
public import QromOT.Efficiency.Cost.BitCode

/-!
# Parameters and primitives of the batch oblivious transfer

`Params` collects every set and primitive the six-flight protocol is generic in:

* the labels `L` with public bit `π`, raw rows `Row` (169), outputs `Fin n` (128), checks
  `Check` (1989), and messages `M`, an elementary abelian 2-group;
* the public setup values of one row (`RowPub`, the matrix `Aᵢ`) and of all rows
  (`SharedPub`, the vector `D_U`);
* the first-message encoding of flight 1: public keys `Key` (an additive group, `𝓡³`) and
  pads `Pad` (`{0,1}⁵⁷⁶` under XOR), the key-generation coins and the secret they carry;
* the row cipher as an abstract interface: two-branch encryption with shared coins, total
  decryption of one branch, and the public format check;
* the seeds: the packet salt `η`, the check seed `ρ`, the output salt `ζ`, the output-map
  seed `(α, β)`; the values of the check and tweak expansions, and the maps from them to
  the check columns `a j`, the tweak `Γ ∈ ker π` and the rows of `B`;
* injective encodings of every oracle value type into the common answer width `w` of the
  main table, and the width `wb` of the separate packet-hash table;
* the binary codes of the components of the oracle addresses (`Oracle/Layout.lean` builds the
  codes of the five port types from them): an enumeration `rowEnum` of the rows, and bit codes
  of keys, pads, seeds, salts, checks, labels, output salts, row ciphertexts and offsets. A
  profile supplies every one; there are no defaults.

No ring, rounding or field arithmetic is modelled here. A concrete instance supplies them.
-/

@[expose] public section

namespace QromOT.BatchOT

/-- The protocol's sets and primitives. -/
structure Params where
  /-- Raw rows, `N = 169`. -/
  Row : Type
  [rowFintype : Fintype Row]
  [rowDecEq : DecidableEq Row]
  /-- Number of transfers, `n = 128`. -/
  n : ℕ
  /-- Check indices, `m = 1989`. -/
  Check : Type
  [checkFintype : Fintype Check]
  [checkDecEq : DecidableEq Check]
  /-- Labels, `𝔽₂²⁷²`. -/
  L : Type
  [labelGroup : AddCommGroup L]
  [labelModule : Module (ZMod 2) L]
  [labelFintype : Fintype L]
  [labelDecEq : DecidableEq L]
  /-- The public bit of a label. -/
  π : L →ₗ[ZMod 2] ZMod 2
  /-- Messages, `{0,1}¹²⁸`. -/
  M : Type
  [msgGroup : AddCommGroup M]
  [msgModule : Module (ZMod 2) M]
  [msgFintype : Fintype M]
  [msgDecEq : DecidableEq M]
  /-- The setup value of one row (`Aᵢ ∈ 𝓡^{3×2}`). -/
  RowPub : Type
  [rowPubFintype : Fintype RowPub]
  /-- The setup value shared by all rows (`D_U ∈ 𝓡²`). -/
  SharedPub : Type
  [sharedFintype : Fintype SharedPub]
  /-- Public keys (`𝓡³`). -/
  Key : Type
  [keyGroup : AddCommGroup Key]
  [keyFintype : Fintype Key]
  [keyDecEq : DecidableEq Key]
  /-- Pads of the two-address encoding (`V = {0,1}⁵⁷⁶`, group law XOR). -/
  Pad : Type
  [padGroup : AddCommGroup Pad]
  [padFintype : Fintype Pad]
  [padDecEq : DecidableEq Pad]
  /-- Secret keys (`sᵢ ∈ 𝓡²`). -/
  Secret : Type
  /-- Key-generation coins (`sᵢ, eᵢ`). -/
  KeyCoins : Type
  [keyCoinsFintype : Fintype KeyCoins]
  /-- The law of the key-generation coins of one row (`CBD₁` coefficients). -/
  keyLaw : PMF KeyCoins
  /-- The secret carried by key-generation coins. -/
  secret : KeyCoins → Secret
  /-- The public key `Aᵢ sᵢ + eᵢ`. -/
  pubKey : RowPub → KeyCoins → Key
  /-- One row ciphertext `(Uᵢ, Vᵢ₀, Vᵢ₁)`. -/
  RowCt : Type
  [rowCtFintype : Fintype RowCt]
  [rowCtDecEq : DecidableEq RowCt]
  /-- Tail offsets (`𝔽_q²⁸¹`). -/
  Offset : Type
  [offsetFintype : Fintype Offset]
  [offsetDecEq : DecidableEq Offset]
  /-- Encryption coins of one row: the shared `yᵢ` and all rounding coins. -/
  EncCoins : Type
  [encCoinsFintype : Fintype EncCoins]
  /-- The law of the encryption coins of one row. -/
  encLaw : PMF EncCoins
  /-- Two-branch encryption of one row with shared coins: setup value, shared setup value,
  the two branch keys, the two plaintexts and the two offsets. -/
  encrypt : RowPub → SharedPub → (ZMod 2 → Key) → (ZMod 2 → L) → (ZMod 2 → Offset) →
    EncCoins → RowCt
  /-- Total decryption of branch `a` with offset `D_a`. -/
  dec : SharedPub → Secret → RowCt → ZMod 2 → Offset → L
  /-- The public range and canonical-form check of a row ciphertext. -/
  formatValid : RowCt → Bool
  /-- The packet salt `η`. -/
  Salt : Type
  [saltFintype : Fintype Salt]
  [saltDecEq : DecidableEq Salt]
  /-- The check seed `ρ`. -/
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedDecEq : DecidableEq Seed]
  /-- The output salt `ζ`. -/
  OutSalt : Type
  [outSaltFintype : Fintype OutSalt]
  [outSaltDecEq : DecidableEq OutSalt]
  /-- The value of the check expansion at one seed (`m` words of 64 bits). -/
  CheckVal : Type
  [checkValFintype : Fintype CheckVal]
  /-- The check column `a j` defined by the check expansion. -/
  column : CheckVal → Check → Row → ZMod 2
  /-- The value of the tweak expansion at one seed. -/
  TweakVal : Type
  [tweakValFintype : Fintype TweakVal]
  /-- The tweak `Γ` defined by the tweak expansion. -/
  tweak : TweakVal → L
  /-- The tweak lies in `ker π`. -/
  tweak_even : ∀ g, π (tweak g) = 0
  /-- The output-map seed `(α, β)`. -/
  OutSeed : Type
  [outSeedFintype : Fintype OutSeed]
  [outSeedDecEq : DecidableEq OutSeed]
  /-- Row `j` of the binary matrix `B` defined by the output-map seed. -/
  outRow : OutSeed → Fin n → Row → ZMod 2
  /-- Answer width of the main table. -/
  w : ℕ
  /-- Answer width of the packet hash (416). -/
  wb : ℕ
  encRowPub : RowPub → BitVec w
  encShared : SharedPub → BitVec w
  encKey : Key → BitVec w
  encPad : Pad → BitVec w
  encCheck : CheckVal → BitVec w
  encTweak : TweakVal → BitVec w
  encBit : ZMod 2 → BitVec w
  encMsg : M → BitVec w
  encRowPub_injective : Function.Injective encRowPub
  encShared_injective : Function.Injective encShared
  encKey_injective : Function.Injective encKey
  encPad_injective : Function.Injective encPad
  encCheck_injective : Function.Injective encCheck
  encTweak_injective : Function.Injective encTweak
  encBit_injective : Function.Injective encBit
  encMsg_injective : Function.Injective encMsg
  /-- The enumeration of the rows; a row is coded by its index in `⌈log₂ |Row|⌉` bits, and the
  rows of a packet or a first message are laid out in this order. -/
  rowEnum : Row ≃ Fin (Fintype.card Row)
  /-- The code of a public key. -/
  keyCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Key
  /-- The code of a pad. -/
  padCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Pad
  /-- The code of a check seed. -/
  seedCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Seed
  /-- The code of a packet salt. -/
  saltCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Salt
  /-- The code of a check index. -/
  checkCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Check
  /-- The code of a label. -/
  labCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode L
  /-- The code of an output salt. -/
  outSaltCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode OutSalt
  /-- The code of a row ciphertext. -/
  rowCtCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode RowCt
  /-- The code of a tail offset. -/
  offsetCode : Cslib.Crypto.Protocols.UC.Quantum.BitCode Offset

attribute [instance] Params.rowFintype Params.rowDecEq Params.checkFintype Params.checkDecEq
  Params.labelGroup Params.labelModule Params.labelFintype Params.labelDecEq
  Params.msgGroup Params.msgModule Params.msgFintype Params.msgDecEq
  Params.rowPubFintype Params.sharedFintype Params.keyGroup Params.keyFintype Params.keyDecEq
  Params.padGroup Params.padFintype Params.padDecEq Params.keyCoinsFintype
  Params.rowCtFintype Params.rowCtDecEq Params.offsetFintype Params.offsetDecEq
  Params.encCoinsFintype Params.saltFintype Params.saltDecEq Params.seedFintype
  Params.seedDecEq Params.outSaltFintype Params.outSaltDecEq Params.checkValFintype
  Params.tweakValFintype Params.outSeedFintype Params.outSeedDecEq

namespace Params

variable (P : Params)

/-- The committed packet `L = (η, D₀, D₁, (Uᵢ, Vᵢ₀, Vᵢ₁)ᵢ)`. -/
abbrev Packet := P.Salt × P.Offset × P.Offset × (P.Row → P.RowCt)

/-- The offset of branch `a`. -/
def offset (D₀ D₁ : P.Offset) (a : ZMod 2) : P.Offset := if a = 0 then D₀ else D₁

/-! ### The two-address first-message encoding of one row -/

/-- The receiver hides key `key` in branch `a`: with fresh pads `z, d` it sends
`t = key - F_a(z)`, `d_a = d` and `d_{1-a} = z + H_a(t, d)`. `F a` and `H a` are the two
address oracles of this row. -/
def hideKey (F : ZMod 2 → P.Pad → P.Key) (H : ZMod 2 → P.Key → P.Pad → P.Pad)
    (a : ZMod 2) (key : P.Key) (z d : P.Pad) : P.Key × (ZMod 2 → P.Pad) :=
  let t := key - F a z
  (t, fun a' => if a' = a then d else z + H a t d)

/-- The sender's key on branch `a`: `z_a = d_{1-a} + H_a(t, d_a)`, `P_a = t + F_a(z_a)`. -/
def openKey (F : ZMod 2 → P.Pad → P.Key) (H : ZMod 2 → P.Key → P.Pad → P.Pad)
    (msg : P.Key × (ZMod 2 → P.Pad)) (a : ZMod 2) : P.Key :=
  msg.1 + F a (msg.2 (a + 1) + H a msg.1 (msg.2 a))

/-- Correctness of the encoding: the sender recovers the hidden key on the hidden branch,
for every pair of address oracles. -/
theorem openKey_hideKey (F : ZMod 2 → P.Pad → P.Key) (H : ZMod 2 → P.Key → P.Pad → P.Pad)
    (hpad : ∀ x : P.Pad, x + x = 0) (a : ZMod 2) (key : P.Key) (z d : P.Pad) :
    P.openKey F H (P.hideKey F H a key z d) a = key := by
  have ha : a + 1 ≠ a := by
    revert a; decide
  simp only [openKey, hideKey, ha, ↓reduceIte, add_assoc, hpad, add_zero, sub_add_cancel]

end Params

end QromOT.BatchOT
