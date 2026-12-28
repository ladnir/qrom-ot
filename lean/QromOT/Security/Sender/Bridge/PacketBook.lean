module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Sender bookkeeping and extraction losses

The first request sets a cut even on a miss. A subsequent read of the target records
the queried packet in the log and flags a disagreement unless it was the first hit.
The loss definitions retain the grouping used by the concrete OT calculations.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open scoped NNReal

/-- Output distinguishing loss with `q` total queries and reads. -/
noncomputable def extractErr₁ (n q : ℕ) : ℝ≥0 :=
  q * (8 * NNReal.sqrt (2 / 2 ^ n))

/-- Late-disagreement loss, charging `r` classical reads separately. -/
noncomputable def extractErr₂ (n q r : ℕ) : ℝ≥0 :=
  extractErr₁ n q + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n)

theorem coe_extractErr₁ (n q : ℕ) : (extractErr₁ n q : ℝ) = q * (8 * √(2 / 2 ^ n)) := by
  simp [extractErr₁, Real.coe_sqrt]

theorem coe_extractErr₂ (n q r : ℕ) :
    (extractErr₂ n q r : ℝ) =
      q * (8 * √(2 / 2 ^ n)) + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n) := by
  rw [extractErr₂, NNReal.coe_add, coe_extractErr₁]
  push_cast
  rfl

/-- Local state of the packet oracle, including its log of post-cut openings. -/
structure Book (X : Type) (n : ℕ) where
  /-- The first requested digest and the optional packet returned for it. -/
  cut : Option ((Fin n → Bool) × Option X)
  /-- Packets read after the cut whose digest was the target. -/
  log : Finset X
  /-- At least one of these packets differs from the first hit. -/
  bad : Bool

namespace Book

variable {X : Type} {n : ℕ}

/-- No extraction has been requested yet. -/
def init : Book X n := ⟨none, ∅, false⟩

/-- The first request records its result. Further requests leave the cut intact. -/
def extract (b : Book X n) (t : Fin n → Bool) (ξ : Option X) : Book X n :=
  match b.cut with
  | none => ⟨some (t, ξ), b.log, b.bad⟩
  | some _ => b

theorem bad_extract {b : Book X n} (hb : b.bad = true) (t : Fin n → Bool) (ξ : Option X) :
    (b.extract t ξ).bad = true := by
  unfold extract
  split <;> exact hb

variable [DecidableEq X]

/-- Log an opening only when the target matches. A prior disagreement persists. -/
def read (b : Book X n) (x : X) (v : Fin n → Bool) : Book X n :=
  ⟨b.cut, if b.cut.map Prod.fst = some v then insert x b.log else b.log,
    b.bad || match b.cut with
      | none => false
      | some (t, ξ) => decide (v = t ∧ some x ≠ ξ)⟩

@[simp] theorem read_cut (b : Book X n) (x : X) (v : Fin n → Bool) :
    (b.read x v).cut = b.cut := rfl

/-- This is the original conditional log update, including its orientation of disequality. -/
theorem read_eq (b : Book X n) (x : X) (v : Fin n → Bool) :
    b.read x v = match b.cut with
      | none => b
      | some (t, ξ) =>
          if v = t then ⟨b.cut, insert x b.log, b.bad || decide (ξ ≠ some x)⟩ else b := by
  rcases b with ⟨_ | ⟨t, ξ⟩, l, bad⟩
  · simp [read]
  · by_cases h : v = t
    · simp [read, h, ne_comm]
    · simp [read, h, Ne.symm h]

end Book

end QromOT.BatchOTq.Sender.Bridge
