import QromOT.Grouped.Certified.Seeded.Foreign
import QromOT.Grouped.Certified.Sizes

/-! # The remaining draws of the sender column test have polynomially many bits

For `shape k` (`n k = k + 1` groups), every draw of the sender column test other than the two
tables is over a type of at most `2 ^ b` elements, `b` an explicit polynomial expression in the
size functions of the instance:

* `columns_card`: the hybrid columns `S.A → S.G → P.Key`, `4 n keySize` bits;
* `coins_card`: the key coins `S.A → S.G → P.KeyCoins`, `4 n kcSize` bits;
* `first_card`: the first packet `S.First`, `n (keySize + 4 n)` bits;
* `masks_card`: the masks `S.Masks`, `8 n²` bits;
* `sender_card`: the sender coins `S.Sender`, at most `senderBits k` bits;
* `receiver_card`: the receiver coins `S.Receiver`, at most `receiverBits k` bits;
* `drawBits_poly`: the sum `drawBits k` of all of these is polynomially bounded.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape FS.Growing
open QromOT.BatchOT.Grouped.Lattice.FourWay

variable (k : ℕ)

private theorem card_bits (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp

private theorem cKey : Fintype.card (batch k).Key = 2 ^ keySize k :=
  (Fintype.card_congr (show (batch k).Key ≃ (Fin (keySize k) → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cKeyCoins : Fintype.card (batch k).KeyCoins = 2 ^ kcSize k :=
  (Fintype.card_congr (show (batch k).KeyCoins ≃ (Fin (kcSize k) → ZMod 2) from
    Equiv.refl _)).trans (card_bits _)
private theorem cEncCoins : Fintype.card (batch k).EncCoins = 2 ^ ecSize k :=
  (Fintype.card_congr (show (batch k).EncCoins ≃ (Fin (ecSize k) → ZMod 2) from
    Equiv.refl _)).trans (card_bits _)
private theorem cPad : Fintype.card (batch k).Pad = 2 ^ (n k * 2) :=
  (Fintype.card_congr (show (batch k).Pad ≃ (Fin (n k * 2) → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cL : Fintype.card (batch k).L = 2 ^ label k :=
  (Fintype.card_congr (show (batch k).L ≃ (Fin (label k) → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cSalt : Fintype.card (batch k).Salt = 2 ^ (2 * k) :=
  (Fintype.card_congr (show (batch k).Salt ≃ (Fin (2 * k) → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cOutSalt : Fintype.card (batch k).OutSalt = 2 ^ n k :=
  (Fintype.card_congr (show (batch k).OutSalt ≃ (Fin (n k) → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cOffset : Fintype.card (batch k).Offset = 1 :=
  (Fintype.card_congr (show (batch k).Offset ≃ (Fin 0 → ZMod 2) from Equiv.refl _)).trans
    (by simp)
private theorem cOutSeed : Fintype.card (batch k).OutSeed = 2 ^ (n k * n k) :=
  (Fintype.card_congr (show (batch k).OutSeed ≃ (Fin (n k) → Fin (n k) → ZMod 2) from
    Equiv.refl _)).trans (by simp [← pow_mul])
private theorem cRow : Fintype.card (batch k).Row = rawRows k :=
  (Fintype.card_congr (show (batch k).Row ≃ Fin (rawRows k) from Equiv.refl _)).trans (by simp)
private theorem cG : Fintype.card (shape k).G = n k :=
  (Fintype.card_congr (show (shape k).G ≃ Fin (n k) from Equiv.refl _)).trans (by simp)
private theorem cA : Fintype.card (shape k).A = 2 ^ 2 :=
  (Fintype.card_congr (show (shape k).A ≃ (Fin 2 → ZMod 2) from Equiv.refl _)).trans
    (card_bits _)
private theorem cH : Fintype.card (shape k).H = 2 :=
  (Fintype.card_congr (show (shape k).H ≃ ZMod 2 from Equiv.refl _)).trans (by simp)
private theorem cD : Fintype.card (shape k).D = 2 ^ (4 * n k) :=
  (Fintype.card_congr (show (shape k).D ≃
    ((Fin (n k) → Fin 2 → ZMod 2) × (Fin (n k) → Fin 2 → ZMod 2)) from Equiv.refl _)).trans
    (by simp [← pow_add]; rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]; ring_nf)
private theorem cRandom : Fintype.card (shape k).codec.Random = 2 ^ label k :=
  (Fintype.card_congr (show (shape k).codec.Random ≃ (Fin (label k) → ZMod 2) from
    Equiv.refl _)).trans (card_bits _)

theorem columns_card :
    Fintype.card ((shape k).A → Switch.Column (shape k)) = 2 ^ (4 * (n k * keySize k)) := by
  simp only [Switch.Column, Fintype.card_fun, cKey, cG, cA, ← pow_mul]
  ring_nf

theorem coins_card :
    Fintype.card ((shape k).A → Switch.Coin (shape k)) = 2 ^ (4 * (n k * kcSize k)) := by
  simp only [Switch.Coin, Fintype.card_fun, cKeyCoins, cG, cA, ← pow_mul]
  ring_nf

theorem first_card : Fintype.card (shape k).First = 2 ^ (n k * (keySize k + 4 * n k)) := by
  simp only [First, Layout.Packet, Fintype.card_fun, Fintype.card_prod, cKey, cD, cG, ← pow_mul,
    ← pow_add]
  ring_nf

theorem masks_card : Fintype.card (shape k).Masks = 2 ^ (8 * (n k * n k)) := by
  simp only [Masks, Index, Fintype.card_fun, Fintype.card_prod, cPad, cG, cA, ← pow_mul]
  ring_nf

/-- The bits of the sender coins. -/
def senderBits : ℕ :=
  rawRows k * label k + label k + 2 * k + n k * 2 * ecSize k + n k * 4 * label k + n k

/-- The bits of the receiver coins. -/
def receiverBits : ℕ := n k * 2 + n k * kcSize k + 2 * (n k * (n k * 2)) + n k * n k

theorem sender_card : Fintype.card (shape k).Sender ≤ 2 ^ senderBits k := by
  have hinj : Function.Injective (fun s : (shape k).Sender =>
      (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)) := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h; simp_all
  refine (Fintype.card_le_of_injective _ hinj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, cRow, cL, cSalt, cOffset, cEncCoins, cG, cH,
    cA, cRandom, cOutSalt, ZMod.card]
  have hd : Fintype.card {δ : (batch k).L // (batch k).π δ = 1} ≤ 2 ^ label k :=
    (Fintype.card_subtype_le _).trans (cL k).le
  calc _ ≤ (2 ^ label k) ^ rawRows k * (2 ^ label k * (2 ^ (2 * k) * (1 ^ 2 *
        (((2 ^ ecSize k) ^ 2) ^ n k * (((2 ^ label k) ^ (2 ^ 2)) ^ n k * 2 ^ n k))))) := by
        gcongr
    _ = 2 ^ senderBits k := by
        simp only [senderBits, one_pow, one_mul, ← pow_mul, ← pow_add]
        ring_nf

theorem receiver_card : Fintype.card (shape k).Receiver ≤ 2 ^ receiverBits k := by
  have hinj : Function.Injective (fun r : (shape k).Receiver =>
      (r.choice, r.key, r.z, r.l, r.matrix)) := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp_all
  refine (Fintype.card_le_of_injective _ hinj).trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, cKeyCoins, cPad, cOutSeed, cG, cA, receiverBits,
    ← pow_mul, ← pow_add]
  ring_nf

/-- All bits drawn by the sender column test besides the two tables. -/
def drawBits : ℕ :=
  4 * (n k * keySize k) + 4 * (n k * kcSize k) + senderBits k + receiverBits k +
    n k * (keySize k + 4 * n k) + 8 * (n k * n k)

/-- **The remaining draws have polynomially many bits.** -/
theorem drawBits_poly : PolynomiallyBounded drawBits := by
  have hn : PolynomiallyBounded n := ppt_bound n_ppt
  have hl : PolynomiallyBounded label := label_poly
  have hkey : PolynomiallyBounded keySize := ppt_bound keySize_ppt
  have hkc : PolynomiallyBounded kcSize := ppt_bound kcSize_ppt
  have hec : PolynomiallyBounded ecSize := ppt_bound ecSize_ppt
  have hr : PolynomiallyBounded rawRows := rawRows_poly
  have c (m : ℕ) : PolynomiallyBounded fun _ : ℕ => m := .const m
  unfold drawBits senderBits receiverBits
  exact ((((((c 4).mul (hn.mul hkey)).add ((c 4).mul (hn.mul hkc))).add
    ((((((hr.mul hl).add hl).add ((c 2).mul .id)).add ((hn.mul (c 2)).mul hec)).add
      ((hn.mul (c 4)).mul hl)).add hn)).add
    ((((hn.mul (c 2)).add (hn.mul hkc)).add ((c 2).mul (hn.mul (hn.mul (c 2))))).add
      (hn.mul hn))).add (hn.mul (hkey.add ((c 4).mul hn)))).add ((c 8).mul (hn.mul hn))

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
