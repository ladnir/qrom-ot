module

public import QromOT.Grouped.SaltLaw

/-! # A packet indexed by the classical output of an arbitrary quantum prefix -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.SaltQuery

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap Finset
open scoped BigOperators Classical

variable {a b : ℕ} {N X Y W R Ω : Type}
  [DecidableEq N] [DecidableEq X] [Fintype N] [Nonempty N] [Fintype X]
  [Fintype Y] [Nonempty Y] [Fintype Ω] [Wires W] [Fintype R] [DecidableEq R]
  (dec : Word a → Option (N × X)) (enc : N → X → Y → Word b)
  (ρ : Init W R) (pre : Prog a b W Ω)
  (post : (N → X → Y) → N → Ω → Closed W Bool) (pick : N → Ω → X)

def before := 𝔼 T, 𝔼 n, score ρ (initial dec enc T pre >>= post T n)

def programmed := 𝔼 T, 𝔼 h, 𝔼 n, score ρ (initial dec enc T pre >>= fun ω =>
  post (put T n (pick n ω) h) n ω)

/-- The same shared table is used for every query before the packet.
The postprocessing is unrestricted and may expose the entire final table. -/
theorem adaptive {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |before dec enc ρ pre post - programmed dec enc ρ pre post pick| ≤
      2 * (Q * 2 / √(Fintype.card N)) := by
  let v : X → Y := Classical.ofNonempty
  let start T n := initial dec enc (Function.update T n v) pre
  let mid := 𝔼 T, 𝔼 n, score ρ (start T n >>= post T n)
  have left : |mid - before dec enc ρ pre post| ≤ Q * 2 / √(Fintype.card N) := by
    unfold mid before
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun T _ =>
      blank dec enc T v ρ pre (post T) cost)
  have eq : mid = 𝔼 T, 𝔼 h, 𝔼 n,
      score ρ (start T n >>= fun ω => post (put T n (pick n ω) h) n ω) := by
    unfold mid start
    rw [expect_comm]
    simp_rw [show ∀ n, (𝔼 T, score ρ (initial dec enc (Function.update T n v) pre >>= post T n)) =
        𝔼 T, 𝔼 h, score ρ (initial dec enc (Function.update T n v) pre >>= fun ω =>
          post (put T n (pick n ω) h) n ω) from
        fun n => resample ρ n v (pick n) (fun T => initial dec enc T pre) (fun T => post T n)]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  have right : |mid - programmed dec enc ρ pre post pick| ≤ Q * 2 / √(Fintype.card N) := by
    rw [eq]
    unfold programmed
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun T _ => ?_)
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun h _ =>
      blank dec enc T v ρ pre (fun n ω => post (put T n (pick n ω) h) n ω) cost)
  rw [two_mul]
  exact (abs_sub_le _ mid _).trans (add_le_add ((abs_sub_comm ..).le.trans left) right)

end QromOT.BatchOT.Grouped.SaltQuery
