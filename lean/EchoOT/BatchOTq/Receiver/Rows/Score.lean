module

public import EchoOT.BatchOTq.Receiver.Rows.Prefix

/-!
# Step 4′: the score, and steps 4 and 4′ together

`rowExp_le`: from `PaperFreshnessQ P` (an assumption), for every rows world `R` and row `i`,

    rowExp H i (Wrows R) ≤ √(paperL Qm) · (τ + √(Qm / |Pad|)),

where `Qm` bounds `Y`'s coherent main-table queries. By `rowExp_eq` the expected potential is an
expectation over `ro` of the score of the program `preProg Y`; the score is at most the root of
`freshScore` with `g = 𝔼_{D₀,D₁} dist²` (`sqScore`, Jensen over the offsets), Jensen over the Born
weights moves the root outside, and `PaperFreshnessQ` applies with `ε = τ²` (`sqScore_mean`).
`rowExp_le_twoLevel` is the same from `TwoLevelFreshnessQ P`.

`rows_gap` (steps 4 and 4′): `|Pr Wtw − Pr Wrows univ| ≤ |Row| · 2 · √(paperL Qm) · (τ +
√(Qm/|Pad|))`, from `Wtw_eq_Wrows_empty` and `telescope`. `rows_gap_twoLevel` is its two-point
version.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability EchoOT.BatchOTq.Receiver.Bind Finset
open scoped BigOperators ENNReal

variable {P : Params}

namespace Score

/-! ### Copied unchanged from `lean/EchoOT/BatchOT/Receiver/Proofs/Score.lean` (model-free)

The averaging and Jensen lemmas, `sqScore` and its properties. (`expect_le_of_forall_le`,
`sq_expect_le` and `zmod2_cases` were also here; they are in `Common/Basic.lean` and `Label.lean`.)
-/

section Averages

variable {ι : Type} [Fintype ι]

theorem expect_le_sqrt (f : ι → ℝ) : 𝔼 x, f x ≤ √(𝔼 x, f x ^ 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sq_expect_le f))

/-- Jensen for the square root: `𝔼 √f ≤ √(𝔼 f)`. -/
theorem expect_sqrt_le {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) : 𝔼 x, √(f x) ≤ √(𝔼 x, f x) := by
  have h := expect_le_sqrt fun x => √(f x)
  have e : 𝔼 x, √(f x) ^ 2 = 𝔼 x, f x :=
    Finset.expect_congr rfl fun x _ => Real.sq_sqrt (hf x)
  rwa [e] at h

/-- Jensen for the square root over weights summing to `1`. -/
theorem sum_mul_sqrt_le (w x : ι → ℝ) (hw : ∀ m, 0 ≤ w m) (hx : ∀ m, 0 ≤ x m)
    (hw1 : ∑ m, w m = 1) : ∑ m, w m * √(x m) ≤ √(∑ m, w m * x m) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun m => √(w m)) (fun m => √(w m) * √(x m))
  have e1 : ∀ m, √(w m) * (√(w m) * √(x m)) = w m * √(x m) := fun m => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw m)]
  have e2 : ∀ m, √(w m) ^ 2 = w m := fun m => Real.sq_sqrt (hw m)
  have e3 : ∀ m, (√(w m) * √(x m)) ^ 2 = w m * x m := fun m => by
    rw [mul_pow, Real.sq_sqrt (hw m), Real.sq_sqrt (hx m)]
  simp only [e1, e2, e3, hw1, one_mul] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end Averages

theorem min_le_sqrt_min {a b c d : ℝ} (hac : a ≤ √c) (hbd : b ≤ √d) : min a b ≤ √(min c d) := by
  rcases min_choice c d with h | h <;> rw [h]
  · exact (min_le_left _ _).trans hac
  · exact (min_le_right _ _).trans hbd

/-- The mean squared distance over the offsets: the score `g` given to the freshness
statements. -/
noncomputable def sqScore (H : RowHiding P) (a : P.RowPub) (DU : P.SharedPub)
    (k : ZMod 2 → P.Key) (h : ZMod 2) : ℝ :=
  𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset, H.dist a DU k (P.offset D₀ D₁) h ^ 2

theorem sqScore_nonneg (H : RowHiding P) (a : P.RowPub) (DU : P.SharedPub)
    (k : ZMod 2 → P.Key) (h : ZMod 2) : 0 ≤ sqScore H a DU k h :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem sqScore_le_one (H : RowHiding P) (a : P.RowPub) (DU : P.SharedPub)
    (k : ZMod 2 → P.Key) (h : ZMod 2) : sqScore H a DU k h ≤ 1 :=
  expect_le_of_forall_le zero_le_one fun D₀ => expect_le_of_forall_le zero_le_one fun D₁ => by
    have h0 := H.dist_nonneg a DU k (P.offset D₀ D₁) h
    have h1 := H.dist_le_one a DU k (P.offset D₀ D₁) h
    nlinarith

/-- The offsets written with branch `1` as the target. -/
theorem offset_eq_one (D₀ D₁ : P.Offset) :
    P.offset D₀ D₁ = fun b => if b = 1 then D₁ else D₀ := by
  funext b
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases b with rfl | rfl
  · simp [Params.offset, h10.symm]
  · simp [Params.offset, h10]

/-- Mean-square hiding in the form the freshness statements take: `ε = τ²`. -/
theorem sqScore_mean (H : RowHiding P) (a : P.RowPub) (DU : P.SharedPub) (h : ZMod 2)
    (k : P.Key) : 𝔼 x : P.Key, sqScore H a DU (fun b => if b = h then x else k) h ≤ H.τ ^ 2 := by
  rcases zmod2_cases h with rfl | rfl
  · calc 𝔼 x : P.Key, sqScore H a DU (fun b => if b = 0 then x else k) 0
        = 𝔼 x : P.Key, 𝔼 D₁ : P.Offset, 𝔼 D₀ : P.Offset,
            H.dist a DU (fun b => if b = 0 then x else k) (P.offset D₀ D₁) 0 ^ 2 :=
          Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _
      _ = 𝔼 D₁ : P.Offset, 𝔼 x : P.Key, 𝔼 D₀ : P.Offset,
            H.dist a DU (fun b => if b = 0 then x else k) (P.offset D₀ D₁) 0 ^ 2 :=
          Finset.expect_comm _ _ _
      _ ≤ H.τ ^ 2 := expect_le_of_forall_le (sq_nonneg _) fun D₁ => H.mean_sq a DU 0 k D₁
  · simp only [sqScore, offset_eq_one]
    rw [Finset.expect_comm]
    exact expect_le_of_forall_le (sq_nonneg _) fun D₀ => H.mean_sq a DU 1 k D₀

/-- Jensen over the offsets: the mean distance is at most the root of `sqScore`. -/
theorem meanDist_le (H : RowHiding P) (a : P.RowPub) (DU : P.SharedPub)
    (k : ZMod 2 → P.Key) (h : ZMod 2) :
    𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset, H.dist a DU k (P.offset D₀ D₁) h ≤
      √(sqScore H a DU k h) :=
  calc _ ≤ 𝔼 D₀ : P.Offset, √(𝔼 D₁ : P.Offset, H.dist a DU k (P.offset D₀ D₁) h ^ 2) :=
        Finset.expect_le_expect fun _ _ => expect_le_sqrt _
    _ ≤ _ := expect_sqrt_le fun _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

end Score

open Score

/-! ### The score at a record -/

/-- The score of row `i` at a record, as a real number. -/
noncomputable def scoreR (H : RowHiding P) (i : P.Row) : Option P.Flight1 × P.Table → ℝ
  | (some f1, T) => score H T f1 i
  | (none, _) => 0

theorem score_nonneg (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row) :
    0 ≤ score H T f1 i :=
  le_min (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => H.dist_nonneg _ _ _ _ _)
    (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => H.dist_nonneg _ _ _ _ _)

theorem potF_ne_top (H : RowHiding P) (i : P.Row) (x : Option P.Flight1 × P.Table) :
    potF H i x ≠ ⊤ := by
  rcases x with ⟨_ | f1, T⟩
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top

theorem potF_toReal (H : RowHiding P) (i : P.Row) (x : Option P.Flight1 × P.Table) :
    (potF H i x).toReal = scoreR H i x := by
  rcases x with ⟨_ | f1, T⟩
  · rfl
  · exact ENNReal.toReal_ofReal (score_nonneg H T f1 i)

/-- Jensen over the offsets, at a record. -/
theorem scoreR_le_sqrt (H : RowHiding P) (i : P.Row) (f : Option P.Flight1) (T : P.Table) :
    scoreR H i (f, T) ≤ √(Freshness.freshScore P (sqScore H) T i f) := by
  cases f with
  | none => exact Real.sqrt_nonneg _
  | some f1 => exact min_le_sqrt_min (meanDist_le H _ _ _ 0) (meanDist_le H _ _ _ 1)

section Bound

variable [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Jensen**: the expected potential is at most the root of the expected `freshScore` of
`preProg Y` with `g = sqScore H`. -/
theorem rowExp_le_sqrt (H : RowHiding P) (i : P.Row) (R : Finset P.Row)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    rowExp H i ((Wrows P encS R).runState Y ρ) ≤
      √(Freshness.expectedFreshScore (preProg Y) (zeroExtend ρ (Wires.card Empty))
        (sqScore H) i) := by
  rw [rowExp_eq encS H i R Y ρ,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (potF_ne_top H i _)]
  simp only [ENNReal.toReal_mul, potF_toReal]
  refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (scoreR_le_sqrt H i x.1 x.2.1) ENNReal.toReal_nonneg) ?_
  exact sum_mul_sqrt_le _ _ (fun _ => ENNReal.toReal_nonneg)
    (fun x => Freshness.freshScore_nonneg P (sqScore_nonneg H) _ _ _)
    (Freshness.sum_roLaw_toReal _ _)

/-- **Step 4′**: from `PaperFreshnessQ`, the expected potential of every row in every rows world
is at most `√(paperL Qm) (τ + √(Qm / |Pad|))`. -/
theorem rowExp_le (hF : PaperFreshnessQ P) (H : RowHiding P) (i : P.Row) (R : Finset P.Row)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) {Qm : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm) :
    rowExp H i ((Wrows P encS R).runState Y ρ) ≤
      √(Freshness.paperL Qm) * (H.τ + √((Qm : ℝ) / Fintype.card P.Pad)) := by
  refine (rowExp_le_sqrt encS H i R Y ρ).trans ?_
  have h := hF (WZ ⊕ Empty) Ref (preProg Y) Qm (preProg_read Y) (preProg_main Y hY)
    (zeroExtend ρ (Wires.card Empty)) i (sqScore H) (H.τ ^ 2) (sqScore_nonneg H)
    (sqScore_le_one H) (sqScore_mean H)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  have hs : 0 ≤ H.τ + √((Qm : ℝ) / Fintype.card P.Pad) :=
    add_nonneg H.τ_nonneg (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq H.τ_nonneg, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hs]

/-- **Step 4′, two-point version**: from `TwoLevelFreshnessQ`, the expected potential is at most
`√2 (2Qm + 1)² √(τ² + 4Qm²/|Pad|)`. -/
theorem rowExp_le_twoLevel (hF : TwoLevelFreshnessQ P) (H : RowHiding P) (i : P.Row)
    (R : Finset P.Row) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) {Qm : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm) :
    rowExp H i ((Wrows P encS R).runState Y ρ) ≤
      √2 * (2 * (Qm : ℝ) + 1) ^ 2 * √(H.τ ^ 2 + 4 * (Qm : ℝ) ^ 2 / Fintype.card P.Pad) := by
  refine (rowExp_le_sqrt encS H i R Y ρ).trans ?_
  have h := hF (WZ ⊕ Empty) Ref (preProg Y) Qm (preProg_read Y) (preProg_main Y hY)
    (zeroExtend ρ (Wires.card Empty)) i (sqScore H) (H.τ ^ 2) (sqScore_nonneg H)
    (sqScore_le_one H) (sqScore_mean H)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  have hY' : 0 ≤ H.τ ^ 2 + 4 * (Qm : ℝ) ^ 2 / Fintype.card P.Pad := by positivity
  have hX : (2 * (Qm : ℝ) + 1) ^ 4 = ((2 * (Qm : ℝ) + 1) ^ 2) ^ 2 := by ring
  rw [Real.sqrt_mul' _ hY', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hX,
    Real.sqrt_sq (sq_nonneg _)]

/-! ### Steps 4 and 4′ -/

/-- **Steps 4 and 4′**: the tweak world and the rows world `univ` are
`|Row| · 2 · √(paperL Qm) · (τ + √(Qm/|Pad|))`-close on every event, for every program `Y` with
at most `Qm` coherent main-table queries, under `PaperFreshnessQ`. -/
theorem rows_gap (hF : PaperFreshnessQ P) (hS : encS.eval = P.encLaw) (H : RowHiding P)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wtw P encS).run Y ρ).toOuterMeasure S).toReal -
        (((Wrows P encS Finset.univ).run Y ρ).toOuterMeasure S).toReal| ≤
      (Fintype.card P.Row : ℝ) * 2 * √(Freshness.paperL Qm) *
        (H.τ + √((Qm : ℝ) / Fintype.card P.Pad)) := by
  rw [Wtw_eq_Wrows_empty P encS Y ρ]
  have h := telescope encS H hS Y ρ S _ (fun R i => rowExp_le encS hF H i R Y ρ hY)
    Finset.univ
  rw [Finset.card_univ] at h
  exact h.trans_eq (by ring)

/-- **Steps 4 and 4′, two-point version**, under `TwoLevelFreshnessQ`. -/
theorem rows_gap_twoLevel (hF : TwoLevelFreshnessQ P) (hS : encS.eval = P.encLaw)
    (H : RowHiding P) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wtw P encS).run Y ρ).toOuterMeasure S).toReal -
        (((Wrows P encS Finset.univ).run Y ρ).toOuterMeasure S).toReal| ≤
      (Fintype.card P.Row : ℝ) * 2 * (√2 * (2 * (Qm : ℝ) + 1) ^ 2 *
        √(H.τ ^ 2 + 4 * (Qm : ℝ) ^ 2 / Fintype.card P.Pad)) := by
  rw [Wtw_eq_Wrows_empty P encS Y ρ]
  have h := telescope encS H hS Y ρ S _
    (fun R i => rowExp_le_twoLevel encS hF H i R Y ρ hY) Finset.univ
  rw [Finset.card_univ] at h
  exact h.trans_eq (by ring)

end Bound

end EchoOT.BatchOTq.Receiver.Rows
