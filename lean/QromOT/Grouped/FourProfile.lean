import QromOT.Grouped.Benchmark
import QromOT.Grouped.WalshSource

/-! # Four-way profiles

These parameters determine the two combinatorial error terms. They do not
specify a particular encryption scheme or bound the cost of its key tests.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Benchmark
open General.Realization.AsymFS
open scoped Classical
set_option maxHeartbeats 650000
set_option exponentiation.threshold 600

inductive Profile where
  | ot128
  | ot256

namespace Profile

def n : Profile → ℕ
  | .ot128 => 128
  | .ot256 => 256

def groups : Profile → ℕ
  | .ot128 => 96
  | .ot256 => 160

def words : Profile → ℕ
  | .ot128 => 3
  | .ot256 => 5

def checks : Profile → ℕ
  | .ot128 => 3456
  | .ot256 => 4864

theorem schedule (p : Profile) :
    (p.groups,p.words,p.checks) = (96,3,3456) ∨ (p.groups,p.words,p.checks) = (160,5,4864) :=
  by cases p <;> decide

end Profile

variable {P : Params} {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
  (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Layout.Pad U) (eG : G ≃ Fin (Fintype.card G))
  (eC : P.Check ≃ Fin (Fintype.card P.Check)) {D : P.Sound} {p : Profile}

/-- Only dimensions are supplied by the instance. Neither a bad-event
probability nor a rank estimate for this particular passing set is an input. -/
structure Parameters (D : P.Sound) (p : Profile) : Prop where
  transfers : P.n = p.n
  extra : D.s = 64
  label : Fintype.card P.L = 2^272
  salt : Fintype.card P.Salt = 2^272
  challenge : Fintype.card P.Seed = 2^272
  digest : P.wb = 416
  packed : D.k = p.words
  checks : D.m = p.checks

theorem sizes (a : Parameters D p) :
    Sizes (four P idx e eG eC) D p.groups p.words p.checks := by
  refine ⟨?_,?_,Fintype.card_fin 2,a.salt,a.label,a.challenge,a.digest,a.packed,a.checks⟩
  · change Fintype.card G = _
    have h := Fintype.card_congr (idx.trans D.rowSplit)
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,a.transfers,a.extra] at h
    have he : p.n + 64 = p.groups * 2 := by cases p <;> decide
    omega
  · change Fintype.card (Fin 2 → ZMod 2) = 4
    simp

/-- The query-dependent Fiat–Shamir term at the illustrative query cap. -/
theorem query_cap {Q : ℕ} (h : Q ≤ 2^80) :
    loss 252 Q < (2:ℝ)⁻¹ ^ 89 := by
  have hq : (Q:ℝ) ≤ 2^80 := by exact_mod_cast h
  unfold loss
  calc
    _ ≤ ((2 * (2:ℝ)^80 + 1)^2 + 2) / 2^252 := by gcongr
    _ < _ := by norm_num

theorem four_correction :
    Walsh.correctionLoss (Fin 2) 64 = (2:ℝ)^(-(213:ℝ)/5) := by
  rw [Walsh.four_loss]
  norm_num

theorem few (p : Profile) :
    Real.sqrt (↑((((4:ℕ) + 1)^2 / 4)^p.groups : ℕ) : ℝ) / (4:ℝ)^p.groups ≤
      (2:ℝ)^(-(213:ℝ)/5) := by
  have h : (2:ℝ)⁻¹ ^ 43 ≤ (2:ℝ)^(-(213:ℝ)/5) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  refine le_trans ?_ h
  rw [div_le_iff₀ (by positivity)]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by cases p <;> norm_num [Profile.groups]⟩

end QromOT.BatchOT.Grouped.Shape.Benchmark
