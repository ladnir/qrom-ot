module

public import QromOT.Grouped.SaltLaw

/-!
# Refreshing the entire pad and offset slice

A slice can contain a shared offset together with every group's pad
table. The first message can be chosen adaptively by a quantum prefix.
Both runs hand the same continuation the whole post-disclosure table.
The change to the prefix costs one salt search term.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.FreshSalt
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap SaltQuery Finset
open scoped BigOperators

variable {a b : ℕ} {N X Y W R Ω : Type} [DecidableEq N]
  [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option (N × X)) (enc : N → X → Y → Word b)

/-- A single draw is shared by all addresses bearing the same salt.
The encoding selects which field of the draw to return. -/
def before (T : N → Y) (pre : Prog a b W Ω) : Closed W Ω :=
  initial decode enc (fun n _ => T n) pre

def swap (n : N) : Equiv.Perm ((N → Y) × Y) :=
  (show Function.Involutive (fun p : (N → Y) × Y =>
    (Function.update p.1 n p.2, p.1 n)) by
    rintro ⟨T,v⟩
    simp).toPerm

variable [Fintype N] [Nonempty N] [Fintype Y] [Nonempty Y]
  (ρ : Init W R) (pre : Prog a b W Ω)
  (post : N → (N → Y) → Ω → Closed W Bool)

omit [Fintype Y] [Nonempty Y] in
private theorem blank (T : N → Y) (v : Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |(𝔼 n, score ρ (before decode enc (Function.update T n v) pre >>= post n T)) -
      (𝔼 n, score ρ (before decode enc T pre >>= post n T))| ≤
      Q * 2 / √(Fintype.card N) := by
  have he (n : N) : Function.update (fun i (_ : X) => T i) n (fun _ => v) =
      (fun i _ => Function.update T n v i) := by
    funext i x
    by_cases h : i = n <;> simp [h]
  have hb := SaltQuery.blank decode enc (fun i _ => T i) (fun _ => v) ρ pre
    (fun n => post n T) hq
  simp_rw [he] at hb
  exact hb

/-- The first term uses a fresh slice from the end of the prefix onward.
The second uses one table throughout. There is no conditioning on the prefix's
output, so aborts and prefixes without a valid first packet are included. -/
theorem refresh {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |(𝔼 n, 𝔼 T : N → Y, 𝔼 v : Y, score ρ
        (before decode enc T pre >>= post n (Function.update T n v))) -
      (𝔼 n, 𝔼 T : N → Y, score ρ (before decode enc T pre >>= post n T))| ≤
      Q * 2 / √(Fintype.card N) := by
  let f (z : (N → Y) × Y) (n : N) :=
    score ρ (before decode enc (Function.update z.1 n z.2) pre >>= post n z.1)
  let g (z : (N → Y) × Y) (n : N) :=
    score ρ (before decode enc z.1 pre >>= post n z.1)
  have hb := (abs_expect_le univ (fun z => (𝔼 n, f z n) - (𝔼 n, g z n))).trans
    (expect_le univ_nonempty (fun z _ => blank decode enc ρ pre post z.1 z.2 hq))
  rw [expect_sub_distrib, expect_comm (f := f), expect_comm (f := g)] at hb
  have he (n : N) : (𝔼 z, f z n) = 𝔼 T, 𝔼 v, score ρ
      (before decode enc T pre >>= post n (Function.update T n v)) := by
    have hs := Fintype.expect_equiv (swap (Y := Y) n) (fun z => f z n)
      (fun z => score ρ (before decode enc z.1 pre >>= post n (Function.update z.1 n z.2)))
      (by
        intro z
        change _ = score ρ (before decode enc (Function.update z.1 n z.2) pre >>=
          post n (Function.update (Function.update z.1 n z.2) n (z.1 n)))
        simp [f])
    exact hs.trans (QromOT.BatchOTq.expect_prod _)
  simp_rw [he] at hb
  simpa only [QromOT.BatchOTq.expect_prod, g, expect_const univ_nonempty] using hb

end QromOT.BatchOT.Grouped.FreshSalt
