module

public import EchoOT.NativeReplayLayout
import all CslibFrontier.Computability.Circuit.Quantum.Basic

/-!
# Measure and reset a padded native output

The output label is copied to a measured register. On that branch a wire
permutation and its known XOR mask restore the canonical memory positions.
Both operations act on the fixed ambient register, so the next activation
can use a different native layout.
-/

public section

namespace EchoOT.NativeReplayOutput

open Cslib.Quantum CircuitSchedule NativeReplayLayout Finset
open scoped BigOperators

variable {R : Type} [Fintype R] {o m k W : ℕ}

abbrev Off (e : Fin o ↪ Fin m) := {j // ¬ ∃ i, e i = j}

def memory (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k) : Fin k ↪ Fin m :=
  rest.symm.toEmbedding.trans (Function.Embedding.subtype _)

noncomputable def split (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k) :
    Bits m ≃ Bits o × Bits k :=
  (splitEquiv e).trans ((Equiv.refl _).prodCongr (Equiv.arrowCongr rest (Equiv.refl Bool)))

theorem split_apply (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k) (z : Bits m) :
    split e rest z = (z ∘ e, z ∘ memory e rest) := by
  unfold split splitEquiv memory
  rfl

noncomputable def read (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k) :
    EuclideanSpace ℂ (R × Bits m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bits o × (R × Bits k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ <|
    ((Equiv.refl R).prodCongr (split e rest)).trans
      ⟨fun (r,o,u) => (o,r,u), fun (o,r,u) => (r,o,u),
        fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩

theorem read_apply (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k)
    (v : EuclideanSpace ℂ (R × Bits m)) (reply : Bits o) (r : R) (z : Bits k) :
    read e rest v (reply,r,z) = v (r,(split e rest).symm (reply,z)) := by
  unfold read
  rfl

/-- Copy the selected computational-basis label into a record register.
This retains every original wire. -/
noncomputable def record {S X : Type} [Fintype S] [Fintype X] [DecidableEq X] (pick : S → X) :
    EuclideanSpace ℂ S →ₗᵢ[ℂ] EuclideanSpace ℂ (X × S) := by
  classical
  exact {
    toFun v := WithLp.toLp 2 fun (x,z) => if pick z = x then v z else 0
    map_add' v u := by ext ⟨x,z⟩; by_cases h : pick z = x <;> simp [h]
    map_smul' c v := by ext ⟨x,z⟩; by_cases h : pick z = x <;> simp [h]
    norm_map' v := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp [apply_ite] }

theorem record_residual {S X : Type} [Fintype S] [Fintype X] [DecidableEq X] (pick : S → X)
    (v : EuclideanSpace ℂ S) (x : X) (z : S) :
    ClassicalPort.residual x (record pick v) z = if pick z = x then v z else 0 := by
  unfold record
  rfl

variable (e : Fin o ↪ Fin m) (rest : Off e ≃ Fin k) (cap : m ≤ W)

abbrev paddedOutput := e.trans (Fin.castLEEmb cap)
abbrev paddedMemory := (memory e rest).trans (Fin.castLEEmb cap)

noncomputable def mask (reply : Bits o) : Bits W :=
  glue (paddedOutput e cap) reply (fun _ => false)

theorem mask_on_output (reply : Bits o) (i : Fin o) :
    mask e cap reply (paddedOutput e cap i) = reply i :=
  glue_apply_emb (paddedOutput e cap) reply (fun _ => false) i

theorem mask_off_output (reply : Bits o) (j : Fin W) (off : ∀ i, paddedOutput e cap i ≠ j) :
    mask e cap reply j = false :=
  glue_of_not _ _ _ off

private theorem mem_off_output (j : Fin k) (i : Fin o) :
    paddedOutput e cap i ≠ paddedMemory e rest cap j := by
  intro eq
  have same : e i = (rest.symm j).1 := (Fin.castLEEmb cap).injective eq
  exact (rest.symm j).2 ⟨i,same⟩

theorem mask_off_memory (reply : Bits o) (j : Fin k) :
    mask e cap reply (paddedMemory e rest cap j) = false :=
  mask_off_output e cap reply _ (mem_off_output e rest cap j)

private theorem partition (z : Bits W) (reply : Bits o) :
    (z ∘ paddedOutput e cap = reply ∧ AgreeOff (Fin.castLEEmb cap) z (fun _ => false)) ↔
      AgreeOff (paddedMemory e rest cap) z (mask e cap reply) := by
  constructor
  · rintro ⟨measured,clean⟩ j unused
    by_cases inside : ∃ i, Fin.castLEEmb cap i = j
    · obtain ⟨i,rfl⟩ := inside
      have realOutput : ∃ x, e x = i := by
        by_contra absent
        apply unused (rest ⟨i,absent⟩)
        change Fin.castLEEmb cap (rest.symm (rest ⟨i,absent⟩)).1 = _
        rw [rest.symm_apply_apply]
      obtain ⟨x,rfl⟩ := realOutput
      exact (congrFun measured x).trans (mask_on_output e cap reply x).symm
    · have off : ∀ i, Fin.castLEEmb cap i ≠ j := fun i eq => inside ⟨i,eq⟩
      exact (clean j off).trans (mask_off_output e cap reply j (fun i => off (e i))).symm
  · intro kept
    refine ⟨funext (fun i => ?_), fun j unused => ?_⟩
    · exact (kept (paddedOutput e cap i) (fun l same => mem_off_output e rest cap l i same.symm)).trans
        (mask_on_output e cap reply i)
    · exact (kept j (fun l => unused (memory e rest l))).trans
        (mask_off_output e cap reply j (fun i => unused (e i)))

/-- On an actual padded state, measuring the native prefix gives the expected
live memory on its original wires, with the measured outcome and clean
padding as the remaining fixed bits. -/
theorem recorded_native (v : EuclideanSpace ℂ (R × Bits m)) (reply : Bits o) :
    ClassicalPort.residual reply
        (record (fun rz : R × Bits W => rz.2 ∘ paddedOutput e cap) (NativeReplayWidth.embed cap v)) =
      joint (embedState (paddedMemory e rest cap) (mask e cap reply))
        (ClassicalPort.residual reply (read e rest v)) := by
  classical
  ext ⟨r,z⟩
  rw [record_residual]
  have source := joint_slice (embedState (Fin.castLEEmb cap) (fun _ => false)) v r
  have dest := joint_slice (embedState (paddedMemory e rest cap) (mask e cap reply))
    (ClassicalPort.residual reply (read e rest v)) r
  change (if z ∘ paddedOutput e cap = reply then
    (ClassicalPort.residual r (joint (embedState (Fin.castLEEmb cap) (fun _ => false)) v)).ofLp z
    else 0) =
    (ClassicalPort.residual r (joint (embedState (paddedMemory e rest cap) (mask e cap reply))
      (ClassicalPort.residual reply (read e rest v)))).ofLp z
  rw [source, dest, embedState_apply, embedState_apply]
  by_cases issued : z ∘ paddedOutput e cap = reply
  · by_cases pad : AgreeOff (Fin.castLEEmb cap) z (fun _ => false)
    · have ok := (partition e rest cap z reply).mp ⟨issued,pad⟩
      simp only [issued,pad,ok,↓reduceIte]
      change v (r,z ∘ Fin.castLEEmb cap) =
        read e rest v (reply,r,z ∘ paddedMemory e rest cap)
      rw [read_apply]
      have eq : z ∘ Fin.castLEEmb cap = (split e rest).symm (reply,z ∘ paddedMemory e rest cap) := by
        apply (split e rest).injective
        rw [Equiv.apply_symm_apply, split_apply]
        exact Prod.ext issued rfl
      rw [eq]
    · have no : ¬ AgreeOff (paddedMemory e rest cap) z (mask e cap reply) :=
        fun h => pad ((partition e rest cap z reply).mpr h).2
      simp only [issued,pad,no,↓reduceIte]
  · have no : ¬ AgreeOff (paddedMemory e rest cap) z (mask e cap reply) :=
      fun h => issued ((partition e rest cap z reply).mpr h).1
    simp only [issued,no,↓reduceIte]

noncomputable def clear (σ : Equiv.Perm (Fin W)) :
    EuclideanSpace ℂ (R × Bits W) →ₗᵢ[ℂ] EuclideanSpace ℂ (Bits o × (R × Bits W)) :=
  (InteractionReadout.recordIso fun reply => joint (move σ (mask e cap reply)).symm.toLinearIsometry).comp
    (record (fun rz : R × Bits W => rz.2 ∘ paddedOutput e cap))

/-- The restoring operation on the fixed ambient register is exact for all
native residual branches, with zeros again outside canonical memory. -/
theorem clear_residual (canonical : Fin k ↪ Fin W) (σ : Equiv.Perm (Fin W))
    (places : ∀ i, σ (canonical i) = paddedMemory e rest cap i)
    (v : EuclideanSpace ℂ (R × Bits m)) (reply : Bits o) :
    ClassicalPort.residual reply (clear e cap σ (NativeReplayWidth.embed cap v)) =
      joint (embedState canonical (fun _ => false)) (ClassicalPort.residual reply (read e rest v)) := by
  unfold clear
  change ClassicalPort.residual reply (InteractionReadout.recordIso _ _) = _
  rw [CircuitSchedule.recordIso_residual]
  change joint (move σ (mask e cap reply)).symm.toLinearIsometry
    (ClassicalPort.residual reply (record (fun rz : R × Bits W => rz.2 ∘ paddedOutput e cap)
      (NativeReplayWidth.embed cap v))) = _
  rw [recorded_native e rest cap v reply]
  let ψ := ClassicalPort.residual reply (read e rest v)
  let f := move σ (mask e cap reply)
  have prepared := move_joint_embed canonical (paddedMemory e rest cap) σ (mask e cap reply)
    places (mask_off_memory e rest cap reply) ψ
  ext ⟨r,z⟩
  have slice := joint_slice f.symm.toLinearIsometry
    (joint (embedState (paddedMemory e rest cap) (mask e cap reply)) ψ) r
  rw [← prepared] at slice
  have middle := joint_slice f.toLinearIsometry (joint (embedState canonical (fun _ => false)) ψ) r
  change ClassicalPort.residual r (joint f.symm.toLinearIsometry
      (joint (embedState (paddedMemory e rest cap) (mask e cap reply)) ψ)) z =
    ClassicalPort.residual r (joint (embedState canonical (fun _ => false)) ψ) z
  rw [← prepared, slice, middle]
  change f.symm (f _) z = _
  rw [f.symm_apply_apply]

end EchoOT.NativeReplayOutput
