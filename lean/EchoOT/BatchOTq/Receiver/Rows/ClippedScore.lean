module

public import EchoOT.BatchOTq.Receiver.Rows.Score
public import EchoOT.BatchOTq.Receiver.FreshnessProof

/-! # A first-moment bound for adaptive branch keys

Apply two-address freshness to the part of a branch's root-mean-square distance
above a public cutoff. This charges rare large distances linearly in their
probability. Both pads may depend on the receiver's complete query computation.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability EchoOT.BatchOTq.Receiver.Bind Finset
open scoped BigOperators ENNReal

variable {P : Params}

private noncomputable def excess (c u : ℝ) : ℝ := max 0 (√u - c)

private theorem excess_le_div {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    excess c u ≤ u / (4 * c) := by
  apply max_le (by positivity)
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [Real.sq_sqrt hu, sq_nonneg (√u - 2*c)]

variable [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The receiver's expected row distance with an arbitrary positive clipping threshold. -/
theorem rowExp_le_clipped (H : RowHiding P) (i : P.Row) (R : Finset P.Row)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) {q : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y q) {c : ℝ} (hc : 0 < c) :
    rowExp H i ((Wrows P encS R).runState Y ρ) ≤
      c + Freshness.paperL q * (√(H.τ ^ 2 / (4*c)) + √((q : ℝ) / Fintype.card P.Pad)) ^ 2 := by
  let g := fun a du k h => excess c (Score.sqScore H a du k h)
  have hmean (a du h k) :
      𝔼 x : P.Key, g a du (fun b => if b = h then x else k) h ≤ H.τ ^ 2 / (4*c) := by
    calc _ ≤ 𝔼 x : P.Key, Score.sqScore H a du (fun b => if b = h then x else k) h / (4*c) :=
          Finset.expect_le_expect fun _ _ => excess_le_div (Score.sqScore_nonneg H _ _ _ _) hc
      _ ≤ _ := by rw [← Finset.expect_div]; exact div_le_div_of_nonneg_right
                    (Score.sqScore_mean H a du h k) (by positivity)
  have hupper a du k h : g a du k h ≤ 1 := by
    have hr := Real.sqrt_le_sqrt (Score.sqScore_le_one H a du k h)
    rw [Real.sqrt_one] at hr
    exact max_le zero_le_one (by linarith)
  have hf := FreshnessProof.paperFreshnessQ P (WZ ⊕ Empty) Ref (preProg Y) q
    (preProg_read Y) (preProg_main Y hY) (zeroExtend ρ (Wires.card Empty))
    i g _ (fun _ _ _ _ => le_max_left _ _) hupper hmean
  refine le_trans ?_ (add_le_add (le_refl c) hf)
  have hpt (f : Option P.Flight1) (T : P.Table) :
      scoreR H i (f, T) ≤ c + Freshness.freshScore P g T i f := by
    rcases f with _ | f
    · change 0 ≤ c + 0
      linarith
    · refine (scoreR_le_sqrt H i (some f) T).trans ?_
      simp only [Freshness.freshScore, ← min_add_add_left]
      apply le_min
      · exact (Real.sqrt_le_sqrt (min_le_left _ _)).trans (by
          dsimp [g, excess]; grind)
      · exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans (by
          dsimp [g, excess]; grind)
  rw [rowExp_eq encS H i R Y ρ,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (potF_ne_top H i _)]
  simp only [ENNReal.toReal_mul, potF_toReal]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (hpt x.1 x.2.1) ENNReal.toReal_nonneg).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Freshness.sum_roLaw_toReal,
    one_mul, Freshness.expectedFreshScore]

/-- Telescope the clipped first moment over all adaptive rows. -/
theorem rows_gap_clipped (hS : encS.eval = P.encLaw) (H : RowHiding P)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {q : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {c : ℝ} (hc : 0 < c) :
    |(((Wtw P encS).run Y ρ).toOuterMeasure S).toReal -
        (((Wrows P encS Finset.univ).run Y ρ).toOuterMeasure S).toReal| ≤
      (Fintype.card P.Row : ℝ) * 2 *
        (c + Freshness.paperL q * (√(H.τ ^ 2 / (4*c)) + √((q : ℝ) / Fintype.card P.Pad)) ^ 2) := by
  rw [Wtw_eq_Wrows_empty P encS Y ρ]
  have h := telescope encS H hS Y ρ S _ (fun R i => rowExp_le_clipped encS H i R Y ρ hY hc)
    Finset.univ
  rw [Finset.card_univ] at h
  exact h.trans_eq (by ring)

end EchoOT.BatchOTq.Receiver.Rows
