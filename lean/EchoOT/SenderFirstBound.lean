module

public import EchoOT.SenderLWE

/-!
# The first-flight bound for the corrupt sender

The raw experiment runs the live prefix on its original random tables. The
two-write experiment programs the first flight, and one LWE sample switches
its opposite key to a normal key. The final experiment draws two labelled
normal-key tapes and addresses before the history selects the receiver choice.
-/

public section

namespace EchoOT.SenderLWE.Replay

open ReceiverPrefix (Key Setup)
open ProofInterface (average)
open AdaptiveProof (average_uniform)
open Cslib Cslib.Probability.PMF SenderProgramming
open scoped BigOperators

variable {q N n w : ℕ} [Fact q.Prime]
variable {Q V Z M U : Type} [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
variable [Fintype Z] [Fintype M] [Fintype U]
variable (E : Replay q N n Q V Z M U w)

/-- The original first-flight score under the actual setup and honest private tape law. -/
@[expose] noncomputable def rawAccept (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, average (tapeLaw noise) fun tape =>
    realAccept (E.pre A) (E.choose A) (E.after A tape) (normalKey A tape)

/-- The two hidden program addresses and the collision cost in the key space. -/
@[expose] noncomputable def firstFlightLoss (q N queries : ℕ) : ℝ :=
  2 * (queries : ℝ) * √(2 / (q : ℝ) ^ N) + ((q : ℝ) ^ N)⁻¹

omit [DecidableEq Q] in
theorem raw_to_programmed (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries) :
    |E.rawAccept noise - E.oneNormal noise| ≤ firstFlightLoss q N queries := by
  rw [rawAccept, oneNormal, ← average_uniform, ← average_uniform]
  apply ProofInterface.average_gap_le
  intro A
  apply ProofInterface.average_gap_le
  intro tape
  have h : (MeasuredQueries.queries (E.before A) : ℝ) ≤ queries := by exact_mod_cast cap A
  have keyCard : Fintype.card (Key q N) = q ^ N := by simp [Key, ZMod.card]
  have gap := SenderProgramming.gap (E.pre A) (E.choose A) (E.after A tape) (normalKey A tape)
  rw [keyCard, Nat.cast_pow] at gap
  refine gap.trans ?_
  unfold firstFlightLoss
  change 2 * (MeasuredQueries.queries (E.before A) : ℝ) * √(2 / (q : ℝ) ^ N) +
      ((q : ℝ) ^ N)⁻¹ ≤ _
  gcongr

/-- Changing the raw first flight to labelled normal keys costs the two-write loss
and the exact single-sample advantage of the constructed replay. -/
theorem raw_to_labelled (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries) :
    |E.rawAccept noise - E.labelledNormal noise| ≤
      firstFlightLoss q N queries + advantage noise (E.reduction noise) := by
  rw [← E.bothNormal_eq_labelled noise, ← E.endpoint_gap noise]
  calc
    _ ≤ |E.rawAccept noise - E.oneNormal noise| + |E.oneNormal noise - E.bothNormal noise| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (E.oneNormal noise) (E.bothNormal noise)]
      exact add_le_add (E.raw_to_programmed noise queries cap) le_rfl

/-- Apply a separately budgeted native LWE hypothesis to the constructed score. -/
theorem raw_to_labelled_within (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries)
    {O : LocalUC.Oracle} {security : ℕ} (encode : Challenge q N n ↪ List Bool)
    (inputLength : ℕ) (budget : Quantum.OracleCircuit.Resources) {ε η : ℝ}
    (secure : DecisionWithin O security encode noise inputLength budget ε)
    (test : NativeTest O security) (cost : test.within encode inputLength budget)
    (implementation : ∀ c, |E.reduction noise c - test.score encode c| ≤ η) :
    |E.rawAccept noise - E.labelledNormal noise| ≤ firstFlightLoss q N queries + (ε + 2 * η) := by
  refine (E.raw_to_labelled noise queries cap).trans (add_le_add le_rfl ?_)
  rw [← E.endpoint_gap noise]
  exact E.endpoint_gap_within noise encode inputLength budget secure test cost implementation

end EchoOT.SenderLWE.Replay
