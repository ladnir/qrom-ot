module

public import EchoOT.BatchOTq.Oracle.Layout
public import EchoOT.BatchOT.Model.Cuts
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# The energy of the main-table gate in the corrupt-sender oracle steps

Steps 2, 10 (the seed-slice refresh, nonce `ρ`) and 11 (the flight-1 programming, nonce `n`) are
`QMachine.abs_sub_run_withInit_le` steps whose only coupled query is the main-table gate: on one
side the gate of `mainFun P (G n)`, on the other that of `mainFun P T`, where `G n` agrees with `T`
off a set of addresses `D n`. The constant `c` of `SumSqBound` is

* `2` when the sets `D n` are pairwise disjoint (`mainEnergy_disjoint`; the seed slices,
  `mainEnergy_seed`);
* `2 √κ` when every address lies in at most `κ` of them (`mainEnergy_cover`; the programmed cells,
  `mainEnergy_first`, with `κ = firstCover P` under `FirstCellsCover P`).

## Main results

* `sum_norm_inSlice_sq_le_cover`: the cover form of `sum_norm_inSlice_sq_le`.
* `mainEnergy_disjoint`, `mainEnergy_cover`, `mainEnergy_seed`, `mainEnergy_first`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Finset
open scoped BigOperators

/-! ### Query slices of a cover -/

section Cover

variable {a b : ℕ} {N : Type*} [Fintype N]

/-- **Query slices of a cover**: if every query lies in at most `κ` of the sets `D n`, their
squared norms sum to at most `κ ‖v‖²`. -/
theorem sum_norm_inSlice_sq_le_cover (D : N → Set (Fin a → Bool)) [∀ n, DecidablePred (· ∈ D n)]
    {κ : ℕ} (hD : ∀ x, (univ.filter fun n => x ∈ D n).card ≤ κ)
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ∑ n, ‖inSlice (b := b) (D n) v‖ ^ 2 ≤ κ * ‖v‖ ^ 2 := by
  simp only [norm_inSlice_sq]
  rw [sum_comm, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD _) (by positivity)

end Cover

variable {P : Params}

/-! ### The main-table gate -/

set_option hygiene false in
/-- The XOR gate of the main table `T`, as a matrix. -/
local notation "MG" T => (xorGate (mainFun P T) :
  Matrix (Fin (bits P.Addr + P.w) → Bool) (Fin (bits P.Addr + P.w) → Bool) ℂ)

/-- **Disjoint changes of the main table**: if `G n` agrees with `T` off `D n`, and the sets `D n`
are pairwise disjoint, the gates of `G n` and `T` have energy constant `2`. -/
theorem mainEnergy_disjoint {N : Type*} [Fintype N] (T : P.Table) (G : N → P.Table)
    (D : N → Finset P.Addr) (hD : Pairwise (Function.onFun Disjoint D))
    (hG : ∀ n a, a ∉ D n → G n a = T a) :
    SumSqBound (fun n => (MG (G n)) - (MG T)) 2 :=
  sum_norm_sq_xorGate_sub_le (mainFun P T) (fun n => mainFun P (G n))
    (fun n => code P.Addr '' ↑(D n))
    (fun _ _ h => (Set.disjoint_image_iff (code P.Addr).injective).mpr
      (Finset.disjoint_coe.mpr (hD h)))
    (fun n x hx => mainFun_eq_of_not_mem (fun a ha => hG n a ha) x hx)

/-- **Changes of the main table on a cover**: if `G n` agrees with `T` off `D n`, and every address
lies in at most `κ` of the sets `D n`, the gates of `G n` and `T` have energy constant `2 √κ`. -/
theorem mainEnergy_cover {N : Type*} [Fintype N] (T : P.Table) (G : N → P.Table)
    (D : N → Finset P.Addr) {κ : ℕ} (hD : ∀ a, (univ.filter fun n => a ∈ D n).card ≤ κ)
    (hG : ∀ n a, a ∉ D n → G n a = T a) :
    SumSqBound (fun n => (MG (G n)) - (MG T)) (2 * √κ) := by
  classical
  intro v
  have hcov : ∀ x : Fin (bits P.Addr) → Bool,
      (univ.filter fun n => x ∈ code P.Addr '' ↑(D n)).card ≤ κ := by
    intro x
    by_cases hx : ∃ a, code P.Addr a = x
    · obtain ⟨a, rfl⟩ := hx
      refine le_trans (card_le_card fun n hn => ?_) (hD a)
      simp only [mem_filter, mem_univ, true_and, Set.mem_image, mem_coe] at hn ⊢
      obtain ⟨a', ha', he⟩ := hn
      rwa [← (code P.Addr).injective he]
    · rw [card_eq_zero.mpr]
      · exact Nat.zero_le _
      · refine filter_eq_empty_iff.mpr fun n _ hn => hx ?_
        obtain ⟨a, _, he⟩ := hn
        exact ⟨a, he⟩
  calc
    _ ≤ ∑ n, (2 * ‖inSlice (b := P.w) (code P.Addr '' ↑(D n)) v‖) ^ 2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_xorGate_sub_apply_le
          (fun x hx => mainFun_eq_of_not_mem (fun a ha => hG n a ha) x hx) v) 2
    _ = 2 ^ 2 * ∑ n, ‖inSlice (b := P.w) (code P.Addr '' ↑(D n)) v‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => mul_pow _ _ _
    _ ≤ 2 ^ 2 * (κ * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_norm_inSlice_sq_le_cover _ hcov v) (by positivity)
    _ = (2 * √κ) ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg κ), mul_assoc]

/-- **The seed-slice refresh** (steps 2 and 10): overwriting the slice of the seed `ρ` by `v`
changes the gate with energy constant `2` over `ρ`. -/
theorem mainEnergy_seed (T v : P.Table) :
    SumSqBound (fun ρ : P.Seed => (MG ((P.seedSlice ρ).piecewise v T)) - (MG T)) 2 :=
  mainEnergy_disjoint T _ P.seedSlice Params.seedSlice_disjoint
    fun _ _ ha => Finset.piecewise_eq_of_notMem _ _ _ ha

/-- **The flight-1 programming** (step 11): programming the four cells of every row, at the nonce
`n`, changes the gate with energy constant `2 √(firstCover P)` over `n`, given the cover bound. -/
theorem mainEnergy_first (hcov : FirstCellsCover P) (T : P.Table)
    (keys : FirstNonce P → P.Row → ZMod 2 → P.Key) :
    SumSqBound (fun n : FirstNonce P =>
      (MG (programFirst T (firstFlight n) (firstPads n) (keys n))) - (MG T))
      (2 * √(firstCover P)) :=
  mainEnergy_cover T _ firstCells hcov fun n a ha => programFirst_same T n (keys n) a ha

end EchoOT.BatchOTq.Sender
