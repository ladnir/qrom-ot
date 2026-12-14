import EchoOT.BatchOTq.Final.Batch169.Hyps
import EchoOT.BatchOTq.Receiver.Case
import EchoOT.BatchOTq.Sender.Case.Chain
import EchoOT.BatchOTq.Passive.Statement

/-!
# The bounds of the four cases at `batch169`, in numbers

The bound of each case, as a function of the main-table count `Qm` and the packet-hash count
`Qb`, with the cardinalities of `batch169` inserted (`|Salt| = |OutSalt| = |Seed| = 2²⁷²`,
`|{Δ // π Δ = 1}| = 2²⁷¹`, `|Pad| = 2⁵⁷⁶`, `|Row| = 169`, `wb = 416`), and then bounded with
`τ ≤ 2⁻²²⁸` and `firstCover ≤ |FirstNonce| / 2⁵⁷⁶`. `2¹³⁵ √2` is `2^135.5`.

* **Receiver** (`receiverBound batch169 rowHiding169`):
  `4 Qb/2¹³⁶ + 338 √(L_Qm) (τ + √(Qm/2⁵⁷⁶)) + 4 Qm/2¹³⁶ + 2 Qm/(2¹³⁵ √2)`
  (`receiverBound169_eq`), at most the same with `τ` replaced by `2⁻²²⁸`
  (`receiverBound169_le`).
* **Sender** (`senderBound batch169 (169/2²⁷¹) (C(2¹⁶⁹,2) 7¹⁹⁸⁵/8¹⁹⁸⁵) 2⁻⁴¹`):
  `4 Qm/2¹³⁶ + 2 Qm √firstCover/√|FirstNonce| + 2 ε₁ + 2 ε₂ + d_aff`, with
  `ε₁ = 8 √2 (Qb+1)/2²⁰⁸` and `ε₂ = ε₁ + 2/2⁴¹⁶ + (32/9)(Qb+1)³/2⁴¹⁶` (`senderBound169_eq`);
  at most `4 Qm/2¹³⁶ + 2 Qm/2²⁸⁸ + 32 √2 (Qb+1)/2²⁰⁸ + (4 + (64/9)(Qb+1)³)/2⁴¹⁶ + d_aff`
  (`senderBound169_le`), and `d_aff < 2^-40.933` (`Profile.dAff_le`).
* **Passive** (`εP batch169 sound169 rowHiding169`):
  `2⁻⁶⁹ + 338 τ + 2 Qm/(2¹³⁵ √2)` (`εP169_eq`), at most `2⁻⁶⁹ + 338 · 2⁻²²⁸ + 2 Qm/(2¹³⁵ √2)`
  (`εP169_le`).
* **Both corrupt**: exact, no bound.
-/

namespace EchoOT.BatchOTq.Final.Batch169

set_option exponentiation.threshold 2048

open EchoOT.BatchOT EchoOT.BatchOT.Instance EchoOT.BatchOT.CorruptSender
open EchoOT.BatchOT.Receiver.Hiding169 (rowHiding169)
open Cslib.Crypto.Protocols.UC.Quantum.Extraction (extractErr₁ extractErr₂ coe_extractErr₁
  coe_extractErr₂)

/-! ### Cardinalities -/

theorem card_salt169 : Fintype.card batch169.Salt = 2 ^ 272 := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_bits 272

theorem card_outSalt169 : Fintype.card batch169.OutSalt = 2 ^ 272 := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_bits 272

/-- The odd labels of `batch169` are the labels with bit `0` equal to `1` (from
`lean/EchoOT/BatchOT/Receiver/Batch169.lean`, `oddEquiv`). -/
def oddEquiv169 : {Δ : Label // pi0 Δ = 1} ≃ (Fin 271 → ZMod 2) where
  toFun Δ := Fin.tail Δ.1
  invFun g := ⟨Fin.cons 1 g, rfl⟩
  left_inv Δ := by
    refine Subtype.ext ?_
    have h0 : (Δ : Label) 0 = 1 := Δ.2
    change (Fin.cons 1 (Fin.tail (Δ : Label)) : Label) = Δ
    calc (Fin.cons 1 (Fin.tail (Δ : Label)) : Label)
        = Fin.cons ((Δ : Label) 0) (Fin.tail (Δ : Label)) := by rw [h0]
      _ = Δ := Fin.cons_self_tail _
  right_inv g := Fin.tail_cons _ _

set_option linter.concreteInstances false in
/-- `|{Δ | π Δ = 1}| = 2²⁷¹`, for every `Fintype` instance. -/
theorem card_odd169 [Fintype {Δ : batch169.L // batch169.π Δ = 1}] :
    Fintype.card {Δ : batch169.L // batch169.π Δ = 1} = 2 ^ 271 := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card {Δ : Label // pi0 Δ = 1} = _
  rw [Nat.card_congr oddEquiv169, natCard_bits]

theorem sqrt_two_pow_double (k : ℕ) : √((2 : ℝ) ^ (2 * k)) = 2 ^ k := by
  rw [pow_mul', Real.sqrt_sq (by positivity)]

theorem sqrt_card_272 : √((2 ^ 272 : ℕ) : ℝ) = 2 ^ 136 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show (272 : ℕ) = 2 * 136 from rfl, sqrt_two_pow_double]

theorem sqrt_card_271 : √((2 ^ 271 : ℕ) : ℝ) = 2 ^ 135 * √2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show (271 : ℕ) = 2 * 135 + 1 from rfl, pow_succ,
    Real.sqrt_mul (by positivity), sqrt_two_pow_double]

/-! ### Receiver -/

/-- **The corrupt-receiver bound at `batch169`.** -/
theorem receiverBound169_eq (Qm Qb : ℕ) :
    Receiver.Case.receiverBound batch169 rowHiding169 Qm Qb =
      4 * Qb / 2 ^ 136 +
        169 * 2 * √(Receiver.Freshness.paperL Qm) *
          (rowHiding169.τ + √((Qm : ℝ) / 2 ^ 576)) +
        4 * Qm / 2 ^ 136 + 2 * Qm / (2 ^ 135 * √2) := by
  rw [Receiver.Case.receiverBound, card_salt169, card_outSalt169, card_row, card_pad,
    card_odd169, sqrt_card_272, sqrt_card_271]
  push_cast
  ring_nf

/-- **The corrupt-receiver bound at `batch169`, with `τ ≤ 2⁻²²⁸`.** -/
theorem receiverBound169_le (Qm Qb : ℕ) :
    Receiver.Case.receiverBound batch169 rowHiding169 Qm Qb ≤
      4 * Qb / 2 ^ 136 +
        169 * 2 * √(Receiver.Freshness.paperL Qm) *
          (2 ^ (-228 : ℤ) + √((Qm : ℝ) / 2 ^ 576)) +
        4 * Qm / 2 ^ 136 + 2 * Qm / (2 ^ 135 * √2) := by
  rw [receiverBound169_eq]
  gcongr
  exact rowHiding169_τ_le

/-! ### Sender -/

/-- E1's error at the packet-hash width `416`: `8 √2 q / 2²⁰⁸`. -/
theorem extractErr₁_416 (q : ℕ) : (extractErr₁ 416 q : ℝ) = q * 8 * √2 / 2 ^ 208 := by
  rw [coe_extractErr₁, Real.sqrt_div' _ (by positivity), show (416 : ℕ) = 2 * 208 from rfl,
    sqrt_two_pow_double]
  ring

/-- E2's error at the packet-hash width `416` and `r = 1`. -/
theorem extractErr₂_416 (q : ℕ) :
    (extractErr₂ 416 q 1 : ℝ) = q * 8 * √2 / 2 ^ 208 + 2 / 2 ^ 416 + 32 / 9 * q ^ 3 / 2 ^ 416 := by
  rw [coe_extractErr₂, Real.sqrt_div' _ (by positivity), show (416 : ℕ) = 2 * 208 from rfl,
    sqrt_two_pow_double]
  push_cast
  ring

/-- The separation constant at `batch169`. -/
noncomputable abbrev ps169 : ℝ := (Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985

/-- **The corrupt-sender bound at `batch169`**, with the three statistical constants summed to
`d_aff`. -/
theorem senderBound169_eq (Qm Qb : ℕ) :
    Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41) Qm Qb =
      4 * Qm / 2 ^ 136 +
        2 * Qm * √(firstCover batch169 : ℝ) / √(Fintype.card (FirstNonce batch169)) +
        2 * ((Qb + 1 : ℕ) * 8 * √2 / 2 ^ 208) +
        2 * ((Qb + 1 : ℕ) * 8 * √2 / 2 ^ 208 + 2 / 2 ^ 416 + 32 / 9 * ((Qb + 1 : ℕ) : ℝ) ^ 3 /
          2 ^ 416) +
        (Profile.dAff : ℝ) := by
  have hw : batch169.wb = 416 := rfl
  rw [Sender.Case.senderBound, hw, extractErr₁_416, extractErr₂_416, card_seed, sqrt_card_272,
    ← statConst169]
  ring

/-- The boundary move at `batch169`: `2 Qm √firstCover / √|FirstNonce| ≤ 2 Qm / 2²⁸⁸`. -/
theorem programTerm169_le (Qm : ℕ) :
    2 * Qm * √(firstCover batch169 : ℝ) / √(Fintype.card (FirstNonce batch169)) ≤
      2 * (Qm : ℝ) / 2 ^ 288 := by
  set N : ℝ := (Fintype.card (FirstNonce batch169) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hpad : ((Fintype.card batch169.Pad : ℕ) : ℝ) = 2 ^ (2 * 288) := by
    rw [card_pad, Nat.cast_pow, Nat.cast_ofNat]
  have hκ : ((firstCover batch169 : ℕ) : ℝ) ≤ N / 2 ^ (2 * 288) := by
    rw [firstCover, ← hpad]
    exact Nat.cast_div_le
  have hs : √((firstCover batch169 : ℕ) : ℝ) ≤ √N / 2 ^ 288 := by
    calc √((firstCover batch169 : ℕ) : ℝ) ≤ √(N / 2 ^ (2 * 288)) := Real.sqrt_le_sqrt hκ
      _ = √N / 2 ^ 288 := by rw [Real.sqrt_div' _ (by positivity), sqrt_two_pow_double]
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  calc 2 * (Qm : ℝ) * √((firstCover batch169 : ℕ) : ℝ) / √N
      ≤ 2 * (Qm : ℝ) * (√N / 2 ^ 288) / √N := by gcongr
    _ = 2 * (Qm : ℝ) / 2 ^ 288 := by field_simp

/-- **The corrupt-sender bound at `batch169`, bounded**:
`4 Qm/2¹³⁶ + 2 Qm/2²⁸⁸ + 32 √2 (Qb+1)/2²⁰⁸ + (4 + (64/9)(Qb+1)³)/2⁴¹⁶ + d_aff`. -/
theorem senderBound169_le (Qm Qb : ℕ) :
    Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41) Qm Qb ≤
      4 * Qm / 2 ^ 136 + 2 * Qm / 2 ^ 288 + 32 * √2 * ((Qb : ℝ) + 1) / 2 ^ 208 +
        (4 + 64 / 9 * ((Qb : ℝ) + 1) ^ 3) / 2 ^ 416 + (Profile.dAff : ℝ) := by
  rw [senderBound169_eq]
  have h := programTerm169_le Qm
  have e : 2 * ((Qb + 1 : ℕ) * 8 * √2 / 2 ^ 208 : ℝ) +
      2 * ((Qb + 1 : ℕ) * 8 * √2 / 2 ^ 208 + 2 / 2 ^ 416 + 32 / 9 * ((Qb + 1 : ℕ) : ℝ) ^ 3 /
        2 ^ 416) =
      32 * √2 * ((Qb : ℝ) + 1) / 2 ^ 208 + (4 + 64 / 9 * ((Qb : ℝ) + 1) ^ 3) / 2 ^ 416 := by
    push_cast
    ring
  linarith

/-! ### Passive -/

/-- **The passive bound at `batch169`**: `2⁻⁶⁹ + 338 τ + 2 Qm / (2¹³⁵ √2)`. -/
theorem εP169_eq (Qm Qb : ℕ) :
    Passive.εP batch169 sound169 rowHiding169 Qm Qb =
      2 ^ (-69 : ℤ) + 338 * rowHiding169.τ + 2 * Qm / (2 ^ 135 * √2) := by
  rw [Passive.εP, sound169_decFail, card_row, card_odd169, sqrt_card_271]
  push_cast
  ring

/-- **The passive bound at `batch169`, with `τ ≤ 2⁻²²⁸`.** -/
theorem εP169_le (Qm Qb : ℕ) :
    Passive.εP batch169 sound169 rowHiding169 Qm Qb ≤
      2 ^ (-69 : ℤ) + 338 * 2 ^ (-228 : ℤ) + 2 * Qm / (2 ^ 135 * √2) := by
  rw [εP169_eq]
  gcongr
  exact rowHiding169_τ_le

end EchoOT.BatchOTq.Final.Batch169
