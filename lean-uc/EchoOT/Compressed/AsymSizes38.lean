import EchoOT.Compressed.AsymParams38

/-! # Uniform unary size programs for every row parameter -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

theorem n_ppt : GrowthTime.U encUnary n := unary_add' id' (const 1)
theorem rows_ppt : GrowthTime.U encUnary rows := unary_add' n_ppt id'
theorem checks_ppt : GrowthTime.U encUnary checks := (Sizing.scheduleGrowth n_ppt).checks
theorem tail_ppt : GrowthTime.U encUnary tail := unary_add' (unary_add' id' (const 5)) rows_ppt
theorem label_ppt : GrowthTime.U encUnary label := unary_add' tail_ppt (const 1)
theorem digest_ppt : GrowthTime.U encUnary digest := (Sizing.scheduleGrowth n_ppt).digest
theorem width_ppt : GrowthTime.U encUnary width :=
  unary_add' (const 10) (unary_mul' (const 4) ((unary_clog_const 2).comp (unary_add' n_ppt (const 1))))
theorem samples_ppt : GrowthTime.U encUnary samples :=
  unary_add' (unary_mul' (unary_add' n_ppt (const 1)) width_ppt) (unary_mul' (const 4) n_ppt)
theorem keySize_ppt : GrowthTime.U encUnary keySize := unary_mul' samples_ppt width_ppt
theorem aSize_ppt : GrowthTime.U encUnary aSize := unary_mul' n_ppt keySize_ppt
theorem kcSize_ppt : GrowthTime.U encUnary kcSize :=
  unary_add' (unary_mul' n_ppt width_ppt) (unary_mul' samples_ppt Gaussian42.tape_ppt)
theorem ecSize_ppt : GrowthTime.U encUnary ecSize :=
  unary_mul' (unary_mul' (const 2) label_ppt) samples_ppt
theorem vSize_ppt : GrowthTime.U encUnary vSize := unary_mul' label_ppt width_ppt
theorem uSize_ppt : GrowthTime.U encUnary uSize :=
  unary_mul' (unary_mul' (const 2) n_ppt) vSize_ppt
theorem answers_ppt : GrowthTime.U encUnary answers :=
  unary_add' (unary_add' (unary_add' (unary_add' (unary_add' aSize_ppt keySize_ppt) n_ppt)
    (unary_mul' checks_ppt (unary_add' (unary_add' rows_ppt checks_ppt) (const 1)))) tail_ppt) (const 1)

theorem bits_card (d : ℕ) : Fintype.card (Bits d) = 2^d := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem bits_width (d : ℕ) : (bitsCode d).width = d := Nat.mul_one _
theorem bits_width_ppt {f : ℕ → ℕ} (hf : GrowthTime.U encUnary f) :
    GrowthTime.U encUnary (fun k => (bitsCode (f k)).width) :=
  unary_mul' hf (const 1)

theorem bits_card_ppt {f : ℕ → ℕ} (hf : GrowthTime.U encUnary f) :
    ComputableInPolyTime (fun k => Fintype.card (Bits (f k))) encUnary encNat :=
  (binary_pow' (const 2) hf).of_enc_eq fun k => congrArg encNat (bits_card (f k))

end EchoOT.BatchOT.FS.Growing38
