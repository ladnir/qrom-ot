module

public import QromOT.Grouped.SaltBound

/-! # Resampling the whole output slice when the final salt is disclosed -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.SaltQuery

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap Finset
open scoped BigOperators Classical

variable {a b : ℕ} {N X Y W R Ω : Type} [DecidableEq N]

def exchangeSlice (n : N) : Equiv.Perm ((N → X → Y) × (X → Y)) :=
  (show Function.Involutive (fun p : (N → X → Y) × (X → Y) =>
    (Function.update p.1 n p.2,p.1 n)) from by rintro ⟨T,h⟩; simp).toPerm

variable [DecidableEq X] [Fintype N] [Nonempty N] [Fintype X] [Fintype Y] [Nonempty Y]
  [Wires W] [Fintype R] [DecidableEq R]
  (dec : Word a → Option (N × X)) (enc : N → X → Y → Word b)
  (ρ : Init W R) (pre : Prog a b W Ω)
  (post : (N → X → Y) → N → Ω → Closed W Bool)

/-- The first-stage output can include both the malicious correction and
the honest sender's late input. No query is charged for a local operation. -/
theorem refresh {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |(𝔼 T, 𝔼 U, 𝔼 n, score ρ (initial dec enc T pre >>= post (Function.update T n U) n)) -
     (𝔼 T, 𝔼 n, score ρ (initial dec enc T pre >>= post T n))| ≤
      Q * 2 / √(Fintype.card N) := by
  have he (n : N) : (𝔼 T, 𝔼 U, score ρ (initial dec enc T pre >>= post (Function.update T n U) n)) =
      𝔼 T, 𝔼 U, score ρ (initial dec enc (Function.update T n U) pre >>= post T n) := by
    have h := Fintype.expect_equiv (exchangeSlice (Y := Y) (X := X) n)
      (fun p => score ρ (initial dec enc p.1 pre >>= post (Function.update p.1 n p.2) n))
      (fun p => score ρ (initial dec enc (Function.update p.1 n p.2) pre >>= post p.1 n))
      (by intro p; simp [exchangeSlice])
    simpa only [QromOT.BatchOTq.expect_prod] using h
  have rotate (f : (N → X → Y) → (X → Y) → N → ℝ) :
      (𝔼 T, 𝔼 U, 𝔼 n, f T U n) = 𝔼 n, 𝔼 T, 𝔼 U, f T U n := by
    rw [expect_comm (f := fun n T => 𝔼 U, f T U n)]
    exact expect_congr rfl fun _ _ => expect_comm ..
  rw [rotate,show (𝔼 n, 𝔼 T, 𝔼 U, score ρ (initial dec enc T pre >>= post (Function.update T n U) n)) =
      𝔼 n, 𝔼 T, 𝔼 U, score ρ (initial dec enc (Function.update T n U) pre >>= post T n) from
      expect_congr rfl (fun n _ => he n), ← rotate,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun T _ => ?_)
  rw [← Fintype.expect_const (ι := X → Y) (𝔼 n, score ρ (initial dec enc T pre >>= post T n)),
    ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun U _ =>
    blank dec enc T U ρ pre (post T) cost)

end QromOT.BatchOT.Grouped.SaltQuery
