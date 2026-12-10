module

public import EchoOT.ClassicalPort

/-!
# A finite interaction with a classical stateful server

At each activation the environment uses its last reply and its retained
quantum workspace to issue a classical command. The server updates its
state and returns a classical reply. Terminal tests may use both the
last reply and the entire retained workspace. Fixing the server's private
random tape gives a deterministic handler of the type used here.
-/

public section

namespace EchoOT.Interaction

open Cslib.Quantum

variable {Q R W T T' : Type} [Fintype Q] [Fintype W]

/-- A quantum activation emits a command while retaining the workspace.
The isometries are semantic operations. Time bounds must come from their
circuit implementations. -/
abbrev Activation (Q R W : Type) [Fintype Q] [Fintype W] :=
  R → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × W)

/-- Weights of different classical histories add. An unnormalized branch
already contains the weight of its prefix, so no division is necessary. -/
@[expose] noncomputable def accept (handle : T → Q → R × T) (test : R → Finset W) :
    List (Activation Q R W) → T → R → EuclideanSpace ℂ W → ℝ
  | [], _, last, ψ => measureProb ψ (test last)
  | step :: rest, s, last, ψ =>
    ∑ q, let (reply, next) := handle s q
      accept handle test rest next reply (ClassicalPort.residual q (step last ψ))

theorem full_event (handle : T → Q → R × T) (steps : List (Activation Q R W))
    (s : T) (last : R) (ψ : EuclideanSpace ℂ W) :
    accept handle (fun _ => Finset.univ) steps s last ψ = ‖ψ‖ ^ 2 := by
  induction steps generalizing s last ψ with
  | nil => exact measureProb_univ _
  | cons a rest ih =>
    simp only [accept, ih]
    simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using
      (ClassicalPort.sum_weight (a last ψ))

theorem probability_bounds (handle : T → Q → R × T) (test : R → Finset W)
    (steps : List (Activation Q R W)) (s : T) (last : R) (ψ : EuclideanSpace ℂ W) :
    0 ≤ accept handle test steps s last ψ ∧
    accept handle test steps s last ψ ≤ ‖ψ‖ ^ 2 := by
  induction steps generalizing s last ψ with
  | nil =>
    exact ⟨measureProb_nonneg _ _, (measureProb_le_measureProb_univ _ _).trans_eq
      (measureProb_univ _)⟩
  | cons a rest ih =>
    constructor
    · exact Finset.sum_nonneg (fun q _ => (ih _ _ _).1)
    · change (∑ q, _) ≤ _
      calc
        _ ≤ ∑ q, ‖ClassicalPort.residual q (a last ψ)‖ ^ 2 :=
          Finset.sum_le_sum (fun q _ => (ih _ _ _).2)
        _ = _ := by
          simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using
            (ClassicalPort.sum_weight (a last ψ))

/-- Agreement of replies and preservation of a state relation at every
reachable command give exact agreement for every adaptive quantum caller. -/
theorem same_replies (left : T → Q → R × T) (right : T' → Q → R × T')
    (rel : T → T' → Prop)
    (stepLaw : ∀ s t, rel s t → ∀ q, (left s q).1 = (right t q).1 ∧
      rel (left s q).2 (right t q).2)
    (test : R → Finset W) (steps : List (Activation Q R W))
    {s : T} {t : T'} (related : rel s t) (last : R) (ψ : EuclideanSpace ℂ W) :
    accept left test steps s last ψ = accept right test steps t last ψ := by
  induction steps generalizing s t last ψ with
  | nil => rfl
  | cons a rest ih =>
    simp only [accept]
    apply Finset.sum_congr rfl
    intro q _
    obtain ⟨reply, next⟩ := stepLaw s t related q
    rw [reply]
    exact ih next _ _

end EchoOT.Interaction
