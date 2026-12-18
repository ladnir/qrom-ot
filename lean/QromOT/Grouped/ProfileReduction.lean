import QromOT.Grouped.Instances
import QromOT.Grouped.FourProfile
/-! # Authenticated four-way reduction with the benchmark parameters -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params}

open Benchmark

variable (D : P.Sound) {p : Benchmark.Profile}
variable {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
  (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Layout.Pad U) (eG : G ≃ Fin (Fintype.card G))
  (eC : P.Check ≃ Fin (Fintype.card P.Check))

/-- The small-set branch is dominated by the Fourier correction cost for both sizes. -/
theorem benchmark_suffix (a : Benchmark.Parameters D p) :
    suffixLoss (four P idx e eG eC) 64 = (2:ℝ)^(-(213:ℝ)/5) := by
  have hs := sizes idx e eG eC a
  unfold suffixLoss
  rw [show Walsh.correctionLoss (four P idx e eG eC).I 64 = (2:ℝ)^(-(213:ℝ)/5) from four_correction]
  refine max_eq_right ?_
  unfold fewLoss tiny
  rw [Fintype.card_fun,hs.groups_eq,hs.branches]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using few p

/-- Only the sender's statistical and oracle terms. The public-key tests
remain explicit in the real/ideal bound. -/
theorem benchmark_sender (a : Benchmark.Parameters D p) (Q : ℕ) :
    senderError (four P idx e eG eC) 64 252 Q =
      General.Realization.AsymFS.loss 252 Q + (2:ℝ)^(-(213:ℝ)/5) +
        Q * 2 / Real.sqrt (Fintype.card P.Pad) := by
  rw [senderError,benchmark_suffix D idx e eG eC a]
  rfl

set_option maxRecDepth 4000 in
set_option exponentiation.threshold 600 in
/-- At the benchmark query cap, the sender terms apart from the key
tests total less than 2⁻⁴² with the 72-byte address pads. -/
theorem benchmark_sender_at_cap (a : Benchmark.Parameters D p)
    (pads : Fintype.card P.Pad = 2^576) {Q : ℕ} (hq : Q ≤ 2^80) :
    senderError (four P idx e eG eC) 64 252 Q < (2:ℝ)⁻¹ ^ 42 := by
  rw [benchmark_sender D idx e eG eC a, pads, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℝ)^576 = ((2:ℝ)^288)^2 by rw [← pow_mul],
    Real.sqrt_sq (by positivity)]
  have h₁ : (2:ℝ)^(-(213:ℝ)/5) ≤ 3/4 * (2:ℝ)⁻¹ ^ 42 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(213:ℝ)/5 * (↑(5:ℕ):ℝ) = -(↑(213:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h₂ : (Q:ℝ) ≤ 2^80 := by exact_mod_cast hq
  calc
    _ ≤ (2:ℝ)⁻¹ ^ 89 + 3/4 * (2:ℝ)⁻¹ ^ 42 + 2^80 * 2 / 2^288 := by
      exact add_le_add (add_le_add (le_of_lt (Benchmark.query_cap hq)) h₁)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by norm_num)) (by positivity))
    _ < _ := by norm_num

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid] [Nonempty P.OutSeed]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty P.RowPub] [Nonempty P.Seed] [Nonempty (CheckSlice P)]
    (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H)

include law both in
/-- Set `p` to `.ot128` or `.ot256`. No dense matrix, counting budget,
slice error bound or correction-extractor premise is required. -/
theorem benchmark_reduction [∀ x, Nonempty ((four P idx e eG eC).Value x)]
    (E : (four P idx e eG eC).Encoding Sid) (a : Benchmark.Parameters D p) :
    E.Reduction sid enc key H 64 252 := by
  have hs := sizes idx e eG eC a
  have h : E.Reduction sid enc key H D.s 252 :=
    global_reduction E sid enc key H (Transcript.seed_four P idx e eG eC) law both D.pad_two
      (OutputSpec.ofSound D) (fourTranslation idx e eG eC)
      (Benchmark.counts hs p.schedule) (Benchmark.rate hs p.schedule)
  rwa [a.extra] at h

end QromOT.BatchOT.Grouped.Shape.Encoding
