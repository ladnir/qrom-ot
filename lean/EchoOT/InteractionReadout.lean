module

public import EchoOT.Interaction

/-!
# Terminal readout of an adaptive classical-message interaction

The output space stores every emitted command followed by the residual quantum workspace.
Commands from different classical histories occupy orthogonal subspaces. A terminal event
selects a workspace outcome according to the classical replies along that history.
-/

public section

namespace EchoOT.InteractionReadout

open Cslib.Quantum
open Interaction (Activation)

variable {Q R W V T : Type} [Fintype Q] [Fintype W]

/-- A history of `n` commands followed by the terminal workspace label. -/
@[expose] def Basis (Q W : Type) : ℕ → Type
  | 0 => W
  | n + 1 => Q × Basis Q W n

instance basisFintype (n : ℕ) : Fintype (Basis Q W n) :=
  match n with
  | 0 => ‹Fintype W›
  | n + 1 => @instFintypeProd Q (Basis Q W n) inferInstance (basisFintype n)

/-- Different commands use their own continuation while retaining the emitted label. -/
@[expose] noncomputable def recordIso [Fintype V]
    (U : Q → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (Q × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × V) where
  toFun := ClassicalPort.recorded U
  map_add' ψ φ := by
    ext ⟨q, v⟩
    change U q (ClassicalPort.residual q (ψ + φ)) v =
      U q (ClassicalPort.residual q ψ) v + U q (ClassicalPort.residual q φ) v
    simp only [map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨q, v⟩
    change U q (ClassicalPort.residual q (c • ψ)) v = c • U q (ClassicalPort.residual q ψ) v
    simp only [map_smul]
    rfl
  norm_map' ψ := by
    have weight := ClassicalPort.sum_weight (ClassicalPort.recorded U ψ)
    have h (q : Q) : ClassicalPort.residual q (ClassicalPort.recorded U ψ) =
        U q (ClassicalPort.residual q ψ) := by rfl
    simp only [ClassicalPort.emit, h, LinearIsometry.norm_map] at weight
    have fixed := ClassicalPort.sum_weight ψ
    change ∑ q, ‖ClassicalPort.residual q ψ‖ ^ 2 = ‖ψ‖ ^ 2 at fixed
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (weight.symm.trans fixed)

/-- Run the activations coherently into distinct history labels. The handler still receives
each issued command as a classical value and carries its private state to the next activation. -/
@[expose] noncomputable def compile (handle : T → Q → R × T) :
    (steps : List (Activation Q R W)) → T → R →
      EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Basis Q W steps.length)
  | [], _, _ => LinearIsometry.id
  | act :: rest, s, last =>
    (recordIso (fun q => compile handle rest (handle s q).2 (handle s q).1)).comp (act last)

/-- Select terminal outcomes in the readout space, including zero-weight branches. -/
@[expose] noncomputable def event (handle : T → Q → R × T) (test : R → Finset W) :
    (n : ℕ) → T → R → Finset (Basis Q W n)
  | 0, _, last => test last
  | n + 1, s, _ => by
    classical
    exact (Finset.univ : Finset (Q × Basis Q W n)).filter
      (fun qv => qv.2 ∈ event handle test n (handle s qv.1).2 (handle s qv.1).1)

/-- For every input vector, including unnormalized residual branches, the single readout
has exactly the accepted weight of the original interaction. -/
theorem compile_accept (handle : T → Q → R × T) (test : R → Finset W)
    (steps : List (Activation Q R W)) (s : T) (last : R) (ψ : EuclideanSpace ℂ W) :
    measureProb (compile handle steps s last ψ) (event handle test steps.length s last) =
      Interaction.accept handle test steps s last ψ := by
  classical
  induction steps generalizing s last ψ with
  | nil => rw [Interaction.accept]; rfl
  | cons a rest ih =>
    refine (ClassicalPort.recorded_event
      (fun q => compile handle rest (handle s q).2 (handle s q).1) (a last ψ)
      (fun q => event handle test rest.length (handle s q).2 (handle s q).1)).trans ?_
    rw [Interaction.accept]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases h : handle s q with
    | mk reply next =>
      simpa only [ClassicalPort.continueWith, ClassicalPort.emit, h] using
        ih next reply (ClassicalPort.residual q (a last ψ))

/-- A common activation horizon gives every table- or transcript-dependent schedule
the same terminal Hilbert space. -/
@[expose] noncomputable def atHorizon (n : ℕ) (handle : T → Q → R × T)
    (steps : List (Activation Q R W)) (length : steps.length = n) (s : T) (last : R) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Basis Q W n) :=
  length ▸ compile handle steps s last

theorem atHorizon_accept (n : ℕ) (handle : T → Q → R × T) (test : R → Finset W)
    (steps : List (Activation Q R W)) (length : steps.length = n) (s : T) (last : R)
    (ψ : EuclideanSpace ℂ W) :
    measureProb (atHorizon n handle steps length s last ψ) (event handle test n s last) =
      Interaction.accept handle test steps s last ψ := by
  subst n
  exact compile_accept handle test steps s last ψ

/-- Add an idle slot to the stored history. This writes the fixed label `idle` in the output
register only. The server receives no command and its state is untouched. -/
@[expose] noncomputable def padOne (idle : Q) {U : Type} [Fintype U] :
    EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × U) := by
  classical
  exact {
    toFun := fun ψ => WithLp.toLp 2 fun qu => if qu.1 = idle then ψ qu.2 else 0
    map_add' := by
      intro ψ φ
      ext ⟨q, u⟩
      by_cases h : q = idle <;> simp [h]
    map_smul' := by
      intro c ψ
      ext ⟨q, u⟩
      by_cases h : q = idle <;> simp [h]
    norm_map' := by
      intro ψ
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [apply_ite, Finset.sum_ite_irrel] }

theorem padOne_event (idle : Q) {U : Type} [Fintype U] (ψ : EuclideanSpace ℂ U) (e : Finset U) :
    measureProb (padOne idle ψ) (Finset.univ ×ˢ e) = measureProb ψ e := by
  classical
  simp [measureProb, padOne, Finset.sum_product, apply_ite, Finset.sum_ite_irrel]

/-- The terminal isometry and event for a program with a specified outcome space. -/
structure Readout (W O : Type) [Fintype W] [Fintype O] where
  post : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ O
  accepts : Finset O

/-- Insert a fixed number of idle labels after execution to reach a common output type. -/
@[expose] noncomputable def pad (idle : Q) {n : ℕ} (r : Readout W (Basis Q W n)) :
    (extra : ℕ) → Readout W (Basis Q W (n + extra))
  | 0 => r
  | k + 1 =>
    let prev := pad idle r k
    ⟨(padOne idle).comp prev.post, Finset.univ ×ˢ prev.accepts⟩

theorem pad_accept (idle : Q) {n : ℕ} (r : Readout W (Basis Q W n)) (k : ℕ)
    (ψ : EuclideanSpace ℂ W) :
    measureProb ((pad idle r k).post ψ) (pad idle r k).accepts =
      measureProb (r.post ψ) r.accepts := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (padOne_event idle ((pad idle r k).post ψ) (pad idle r k).accepts).trans ih

/-- Compile every schedule of length at most `n` into one terminal outcome space, independent
of the server's table, classical history and stopping time. -/
@[expose] noncomputable def bounded (n : ℕ) (idle : Q) (handle : T → Q → R × T)
    (test : R → Finset W) (steps : List (Activation Q R W)) (bound : steps.length ≤ n)
    (s : T) (last : R) : Readout W (Basis Q W n) :=
  (Nat.add_sub_of_le bound) ▸
    pad idle ⟨compile handle steps s last, event handle test steps.length s last⟩ (n - steps.length)

private theorem transported_accept {n m : ℕ} (h : n = m) (r : Readout W (Basis Q W n))
    (ψ : EuclideanSpace ℂ W) :
    let r' : Readout W (Basis Q W m) := h ▸ r
    measureProb (r'.post ψ) r'.accepts = measureProb (r.post ψ) r.accepts := by
  subst m
  rfl

theorem bounded_accept (n : ℕ) (idle : Q) (handle : T → Q → R × T) (test : R → Finset W)
    (steps : List (Activation Q R W)) (bound : steps.length ≤ n) (s : T) (last : R)
    (ψ : EuclideanSpace ℂ W) :
    let r := bounded n idle handle test steps bound s last
    measureProb (r.post ψ) r.accepts = Interaction.accept handle test steps s last ψ := by
  let r : Readout W (Basis Q W steps.length) :=
    ⟨compile handle steps s last, event handle test steps.length s last⟩
  exact (transported_accept (Nat.add_sub_of_le bound) (pad idle r (n - steps.length)) ψ).trans
    ((pad_accept idle r (n - steps.length) ψ).trans (compile_accept handle test steps s last ψ))

end EchoOT.InteractionReadout

