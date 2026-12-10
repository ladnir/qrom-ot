module

public import EchoOT.NativeReplayWidth
import all CslibFrontier.Computability.Circuit.Quantum.Input
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform

/-!
# Fixed-width input and output wire moves

The active actor's live memory can move between a canonical position and
its current native input block. Its classical input is a fixed XOR mask
off that block. After a measured output has been recorded, the retained
register can be repacked into a canonical zero-padded position. Reference
slices are retained throughout these operations.
-/

public section

namespace EchoOT.NativeReplayLayout

open Cslib.Quantum CircuitSchedule Turing.MultiTapeTM

variable {W k : ℕ} {R : Type} [Fintype R]

/-- The wire move and XOR mask act on computational-basis labels. -/
def label (σ : Equiv.Perm (Fin W)) (mask : Bits W) : Equiv.Perm (Bits W) :=
  (Equiv.arrowCongr σ (Equiv.refl Bool)).trans (Equiv.addRight mask)

theorem label_symm (σ : Equiv.Perm (Fin W)) (mask z : Bits W) (i : Fin W) :
    (label σ mask).symm z i = z (σ i) - mask (σ i) := by
  unfold label
  rfl

noncomputable def move (σ : Equiv.Perm (Fin W)) (mask : Bits W) :
    Qubits W ≃ₗᵢ[ℂ] Qubits W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (label σ mask)

theorem move_embed (src dst : Fin k ↪ Fin W) (σ : Equiv.Perm (Fin W)) (mask : Bits W)
    (relocated : ∀ i, σ (src i) = dst i) (untouched : ∀ i, mask (dst i) = false)
    (v : Qubits k) :
    move σ mask (embedState src (fun _ => false) v) = embedState dst mask v := by
  ext z
  change (embedState src (fun _ => false) v).ofLp ((label σ mask).symm z) =
    (embedState dst mask v).ofLp z
  rw [embedState_apply, embedState_apply]
  have memory : (label σ mask).symm z ∘ src = z ∘ dst := by
    funext i
    change (label σ mask).symm z (src i) = z (dst i)
    rw [label_symm, relocated i, untouched i]
    exact sub_zero _
  have other : AgreeOff src ((label σ mask).symm z) (fun _ => false) ↔ AgreeOff dst z mask := by
    constructor
    · intro agree j hj
      have source : ∀ i, src i ≠ σ.symm j := by
        intro i bad
        apply hj i
        rw [← relocated i, bad, σ.apply_symm_apply]
      have eq := agree (σ.symm j) source
      change (label σ mask).symm z (σ.symm j) = false at eq
      rw [label_symm, σ.apply_symm_apply] at eq
      exact sub_eq_zero.mp eq
    · intro agree j hj
      have target : ∀ i, dst i ≠ σ j := by
        intro i bad
        exact hj i (σ.injective ((relocated i).trans bad))
      change (label σ mask).symm z j = false
      rw [label_symm, agree _ target]
      exact sub_self _
  by_cases h : AgreeOff dst z mask
  · simp only [h, other.mpr h, memory, ↓reduceIte]
  · have no : ¬AgreeOff src ((label σ mask).symm z) (fun _ => false) :=
      fun yes => h (other.mp yes)
    simp only [h, no, ↓reduceIte]

theorem move_joint_embed (src dst : Fin k ↪ Fin W) (σ : Equiv.Perm (Fin W)) (mask : Bits W)
    (relocated : ∀ i, σ (src i) = dst i) (untouched : ∀ i, mask (dst i) = false)
    (v : EuclideanSpace ℂ (R × Bits k)) :
    joint (move σ mask).toLinearIsometry (joint (embedState src (fun _ => false)) v) =
      joint (embedState dst mask) v := by
  ext ⟨r,z⟩
  have left := joint_slice (move σ mask).toLinearIsometry
    (joint (embedState src (fun _ => false)) v) r
  have right := joint_slice (embedState dst mask) v r
  have source := joint_slice (embedState src (fun _ => false)) v r
  have moved : (move σ mask).toLinearIsometry
      (ClassicalPort.residual r (joint (embedState src (fun _ => false)) v)) =
      embedState dst mask (ClassicalPort.residual r v) := by
    rw [source]
    exact move_embed src dst σ mask relocated untouched _
  rw [moved] at left
  exact congrArg (fun u : Qubits W => u z) (left.trans right.symm)

/-- Any finite placements of the same memory register admit a wire
permutation carrying the input positions to the required positions. -/
theorem exists_move (src dst : Fin k ↪ Fin W) :
    ∃ σ : Equiv.Perm (Fin W), ∀ i, σ (src i) = dst i := by
  classical
  let e := (Function.Embedding.toEquivRange src).symm.trans (Function.Embedding.toEquivRange dst)
  refine ⟨Equiv.extendSubtype e, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (src i) ⟨i,rfl⟩]
  change dst ((Function.Embedding.toEquivRange src).symm ((Function.Embedding.toEquivRange src) i)) = dst i
  rw [Equiv.symm_apply_apply]

/-- Measure on the given computational-basis split and restore the
retained register by a fixed isometry for each observed branch. -/
noncomputable def readout {U X : Type} [Fintype U] [Fintype X]
    (split : Bits W ≃ X × U)
    (restore : X → EuclideanSpace ℂ (R × U) →ₗᵢ[ℂ] EuclideanSpace ℂ (R × Bits W)) :
    EuclideanSpace ℂ (R × Bits W) →ₗᵢ[ℂ] EuclideanSpace ℂ (X × (R × Bits W)) :=
  (InteractionReadout.recordIso restore).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (((Equiv.refl R).prodCongr split).trans
        ⟨fun (r,o,u) => (o,r,u), fun (o,r,u) => (r,o,u),
          fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩)).toLinearIsometry

theorem readout_residual {U X : Type} [Fintype U] [Fintype X]
    (split : Bits W ≃ X × U)
    (restore : X → EuclideanSpace ℂ (R × U) →ₗᵢ[ℂ] EuclideanSpace ℂ (R × Bits W))
    (v : EuclideanSpace ℂ (R × Bits W)) (o : X) :
    ClassicalPort.residual o (readout split restore v) =
      restore o (WithLp.toLp 2 fun (r,u) => v (r,split.symm (o,u))) := by
  unfold readout
  change ClassicalPort.residual o (InteractionReadout.recordIso restore _) = _
  rw [CircuitSchedule.recordIso_residual]
  rfl

/-- The fixed emission alphabet can hold every native readout. Initialize
extra outcome bits to zero without changing the retained register. -/
noncomputable def widenOutcome {U : Type} [Fintype U] {small large : ℕ}
    (cap : small ≤ large) :
    EuclideanSpace ℂ (Bits small × U) →ₗᵢ[ℂ] EuclideanSpace ℂ (Bits large × U) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm U (Bits large))).toLinearIsometry.comp
    ((joint (embedState (Fin.castLEEmb cap) (fun _ => false))).comp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm (Bits small) U)).toLinearIsometry)

theorem widenOutcome_residual {U : Type} [Fintype U] {small large : ℕ}
    (cap : small ≤ large) (v : EuclideanSpace ℂ (Bits small × U)) (o : Bits large) :
    ClassicalPort.residual o (widenOutcome cap v) =
      if AgreeOff (Fin.castLEEmb cap) o (fun _ => false) then
        ClassicalPort.residual (o ∘ Fin.castLEEmb cap) v else 0 := by
  classical
  ext u
  change (ClassicalPort.residual u (joint (embedState (Fin.castLEEmb cap) (fun _ => false))
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm (Bits small) U) v))).ofLp o = _
  rw [joint_slice, embedState_apply]
  split <;> rfl

section NativeInput

variable {m : ℕ}

private theorem glue_twice (e : Fin k ↪ Fin m) (f : Fin m ↪ Fin W)
    (s : Bits k) (x : Bits m) (y : Bits W) :
    glue f (glue e s x) y = glue (e.trans f) s (glue f x y) := by
  funext j
  by_cases inside : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := inside
    rw [glue_apply_emb]
    by_cases inside' : ∃ l, e l = i
    · obtain ⟨l,rfl⟩ := inside'
      have on : f (e l) = (e.trans f) l := rfl
      rw [on, glue_apply_emb, glue_apply_emb]
    · rw [glue_of_not _ _ _ (fun l eq => inside' ⟨l,eq⟩)]
      have off : ∀ l, (e.trans f) l ≠ f i := fun l eq => inside' ⟨l,f.injective eq⟩
      rw [glue_of_not _ _ _ off, glue_apply_emb]
  · rw [glue_of_not _ _ _ (fun i eq => inside ⟨i,eq⟩)]
    have off : ∀ l, (e.trans f) l ≠ j := fun l eq => inside ⟨e l,eq⟩
    rw [glue_of_not _ _ _ off, glue_of_not _ _ _ (fun i eq => inside ⟨i,eq⟩)]

theorem embedState_twice (e : Fin k ↪ Fin m) (f : Fin m ↪ Fin W)
    (x : Bits m) (y : Bits W) (v : Qubits k) :
    embedState f y (embedState e x v) = embedState (e.trans f) (glue f x y) v := by
  calc
    _ = embedState f y (∑ z, v.ofLp z • ket (glue e z x)) :=
      congrArg (embedState f y) (embedState_eq_sum e x v)
    _ = ∑ z, v.ofLp z • ket (glue (e.trans f) z (glue f x y)) := by
      simp only [map_sum, map_smul, embedState_ket, glue_twice]
    _ = _ := (embedState_eq_sum _ _ _).symm

variable (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool)
variable (cap : (CircuitPort.Description F n x).width ≤ W)

abbrev encodedInput : List Bool := encPair encUnary encBits (n,x)

def inputWires : Fin (CircuitPort.Description F n x).quantumInputWidth ↪ Fin W :=
  (blockEmb (2 * n + 1 + x.length) (F.wellFormed n x.length).input_le).trans (Fin.castLEEmb cap)

noncomputable def inputMask : Bits W :=
  glue (Fin.castLEEmb cap) (inputState (CircuitPort.Description F n x).width (encodedInput n x))
    (fun _ => false)

theorem inputMask_clean (i : Fin (CircuitPort.Description F n x).quantumInputWidth) :
    inputMask F n x cap (inputWires F n x cap i) = false := by
  unfold inputMask inputWires
  rw [Function.Embedding.trans_apply, glue_apply_emb]
  have inputLength : (encodedInput n x).length = 2 * n + 1 + x.length := by
    simp only [encodedInput, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  have off : (encodedInput n x).length ≤
      ((blockEmb (2 * n + 1 + x.length) (F.wellFormed n x.length).input_le) i).val := by
    rw [inputLength, blockEmb_apply_val]
    omega
  simp only [inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none off, Option.getD_none]

/-- A reversible gate at the fixed width prepares the genuine native
input on the padded active wires. The wire permutation is fixed by the
classical layout, and the mask is the actual encoded input. -/
theorem prepareNative (canonical : Fin (CircuitPort.Description F n x).quantumInputWidth ↪ Fin W)
    (σ : Equiv.Perm (Fin W)) (places : ∀ i, σ (canonical i) = inputWires F n x cap i)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) :
    joint (move σ (inputMask F n x cap)).toLinearIsometry
      (joint (embedState canonical (fun _ => false)) v) =
      NativeReplayWidth.embed cap (joint (F.initialState n x) v) := by
  rw [move_joint_embed canonical (inputWires F n x cap) σ _ places (inputMask_clean F n x cap)]
  ext ⟨r,z⟩
  have left := joint_slice (embedState (inputWires F n x cap) (inputMask F n x cap)) v r
  have right := joint_slice (embedState (Fin.castLEEmb cap) (fun _ => false)) (joint (F.initialState n x) v) r
  have source := joint_slice (F.initialState n x) v r
  rw [source, UniformOracleCircuitFamily.initialState_apply, embedState_twice] at right
  exact congrArg (fun u : Qubits W => u z) (left.trans right.symm)

end NativeInput

end EchoOT.NativeReplayLayout
