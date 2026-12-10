module

public import EchoOT.AdaptiveProof

/-!
# Why the computational proof test class needs a concrete admission rule

A test class is part of the generic proof security definition. An empty
class certifies any proof family with zero error. This file exhibits a
specific zero-query test for which such a certificate supplies no bound.
-/

public section

namespace EchoOT.NativeProofAdmission

open ProofInterface Cslib.Quantum
open scoped BigOperators

section Empty

variable {K A V I W P PC SC : Type} {w : ℕ} [Fintype K] [Fintype A]

@[expose] def emptyClass (valid : I → W → Prop) : Admissible K A V I W P w valid where
  completeness := fun _ => False
  soundness := fun _ => False
  zeroKnowledge := fun _ => False

@[expose] def emptyAdaptive (valid : I → W → Prop) : AdaptiveProof.Admissible K A V I W P w valid where
  allows := fun _ => False

theorem satisfies_empty [DecidableEq K] [Nonempty K] [DecidableEq A] [Fintype V]
    [Nonempty V] [Fintype PC] [Fintype SC] (valid : I → W → Prop)
    (S : Scheme A V I W P PC SC) :
    Satisfies valid S (emptyClass (K := K) (w := w) valid) 0 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ impossible
    exact False.elim impossible
  · intro _ _ _ _ _ impossible
    exact False.elim impossible
  · intro _ _ _ _ _ _ _ impossible
    exact False.elim impossible

theorem adaptive_empty [DecidableEq K] [DecidableEq A] [Fintype V] [Fintype PC] [Fintype SC]
    (valid : I → W → Prop) (S : Scheme A V I W P PC SC) :
    AdaptiveProof.ZeroKnowledge valid S (emptyAdaptive (K := K) (w := w) valid) 0 := by
  intro _ _ _ _ _ disagrees
  exact False.elim disagrees

end Empty

def allTrue (_ _ : Unit) : Prop := True

noncomputable def rejects : Scheme Unit Unit Unit Unit Unit Unit Unit where
  prove _ _ _ := .done ()
  verify _ _ := .done false
  simulate _ _ := .done ()
  proverTape := PMF.pure ()
  simTape := PMF.pure ()

private def encodeUnit : Unit ↪ BitVec 0 :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

noncomputable def noQueries : CompletenessTest Unit Unit Unit Unit Unit Unit Unit 0 allTrue where
  pre :=
    { mr := encodeUnit, proof := encodeUnit, schedule := .start
      state := ket ((.inl (),0),())
      normalized := norm_ket _ }
  select _ := some ⟨((),()), True.intro⟩

/-- The empty class's zero-error conclusion need not apply even to the
admissible-cost test that simply issues a fixed valid request. -/
theorem noQueries_error : Experiment.completenessError rejects noQueries.pre noQueries.select = 1 := by
  change ProofInterface.average rejects.proverTape
    (fun _ => Experiment.score noQueries.pre (fun _ _ ψ => ‖ψ‖ ^ 2)) = 1
  have score : Experiment.score noQueries.pre (fun _ _ ψ => ‖ψ‖ ^ 2) = 1 := by
    unfold Experiment.score
    calc
      _ = Finset.expect Finset.univ (fun _ : Tables Unit Unit Unit => (1 : ℝ)) := by
        exact Finset.expect_congr rfl (fun H _ => noQueries.pre.branch_total H)
      _ = 1 := Finset.expect_const Finset.univ_nonempty _
  simp only [score, ProofInterface.average_const]

theorem empty_does_not_imply_queryBound :
    Satisfies allTrue rejects (emptyClass (K := Unit) (w := 0) allTrue) 0 0 0 ∧
      ¬ Satisfies allTrue rejects
        (Admissible.queryBudgets (K := Unit) (Proof := Unit) (width := 0) allTrue 0 0 0) 0 0 0 := by
  refine ⟨satisfies_empty allTrue rejects, ?_⟩
  intro secure
  have false := secure.completeness noQueries (show MeasuredQueries.queries noQueries.pre.schedule ≤ 0 from le_rfl)
  rw [noQueries_error] at false
  norm_num at false

end EchoOT.NativeProofAdmission
