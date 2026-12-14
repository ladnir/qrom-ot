module

public import EchoOT.NativeImplementationBatchState

/-!
# Private factors of native dispatch

Linearity forces a common private factor when a retained-state statement holds
for every input. This ensures that native dispatch preserves coherences with
registers held by the other controller.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Finset
open scoped BigOperators

abbrev Spare {logical width : ℕ} (E : Fin logical ↪ Fin width) :=
  ({j // ¬ ∃ i, E i = j} → Bool)

theorem Retains.common_factor {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {P : (Fin width → Bool) → Prop} (T : Qubits logical →ₗ[ℂ] Qubits width)
    (retains : ∀ ψ, T ψ ∈ Retains E P ψ) :
    ∃ spare : Spare E → ℂ, ∀ ψ z,
      (T ψ).ofLp z = ψ.ofLp (z ∘ E) * spare (z ∘ Subtype.val) := by
  classical
  let jo (i : Fin logical → Bool) (d : Spare E) := (splitEquiv E).symm (i,d)
  have fibers (i : Fin logical → Bool) (d : Spare E) :
      jo i d ∘ E = i ∧ (jo i d ∘ Subtype.val) = d := by
    have h := (splitEquiv E).apply_symm_apply (i,d)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have factor (ψ : Qubits logical) :
      ∃ a : Spare E → ℂ, ∀ i d, (T ψ).ofLp (jo i d) = ψ.ofLp i * a d := by
    obtain ⟨a, ha⟩ := Retains.factor (retains ψ)
    exact ⟨a, fun i d => by rw [ha, (fibers i d).1, (fibers i d).2]⟩
  let zeroLabel : Fin logical → Bool := fun _ => false
  let spare (d : Spare E) := (T (ket zeroLabel)).ofLp (jo zeroLabel d)
  have ket_factor (i j : Fin logical → Bool) (d : Spare E) :
      (T (ket i)).ofLp (jo j d) = (ket i).ofLp j * spare d := by
    obtain ⟨a, ha⟩ := factor (ket i)
    have own : a d = spare d := by
      by_cases hl : i = zeroLabel
      · subst i
        simpa [spare, ket_apply] using (ha zeroLabel d).symm
      · obtain ⟨b, hb⟩ := factor (ket i + ket zeroLabel)
        obtain ⟨c, hc⟩ := factor (ket zeroLabel)
        have atI := hb i d
        have atZero := hb zeroLabel d
        simp [ha, hc, ket_apply, hl, Ne.symm hl] at atI atZero
        have cZero : c d = spare d := by simpa [spare, ket_apply] using (hc zeroLabel d).symm
        exact atI.trans (atZero.symm.trans cZero)
    rw [ha, own]
  refine ⟨spare, fun ψ z => ?_⟩
  let i := z ∘ E
  let d : Spare E := z ∘ Subtype.val
  have recover : jo i d = z := (splitEquiv E).symm_apply_apply z
  have expanded : ψ = ∑ j : Fin logical → Bool, ψ.ofLp j • ket j := by
    ext j
    simp [ket_apply, smul_eq_mul, mul_ite]
  nth_rw 1 [expanded]
  conv_lhs => rw [← recover]
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket_factor, ← mul_assoc, ← Finset.sum_mul]
  simp [ket_apply, mul_ite, i, d]

theorem factor_norm_sq {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {ψ : Qubits logical} {v : Qubits width} {spare : Spare E → ℂ}
    (dec : ∀ z, v.ofLp z = ψ.ofLp (z ∘ E) * spare (z ∘ Subtype.val)) :
    ‖v‖ ^ 2 = ‖ψ‖ ^ 2 * ∑ d, ‖spare d‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : (Fin logical → Bool) × Spare E,
        ‖ψ.ofLp i.1‖ ^ 2 * ‖spare i.2‖ ^ 2 := by
      apply Fintype.sum_equiv (splitEquiv E)
      intro z
      simp only [dec, norm_mul, mul_pow, splitEquiv_apply_fst, splitEquiv_apply_snd]
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_mul]

/-- Measuring an arbitrary event on the retained logical register has
exactly the logical Born probability when the private factor is unit. -/
theorem factor_measure {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {ψ : Qubits logical} {v : Qubits width} {spare : Spare E → ℂ}
    (dec : ∀ z, v.ofLp z = ψ.ofLp (z ∘ E) * spare (z ∘ Subtype.val))
    (unit : (∑ d, ‖spare d‖ ^ 2) = 1)
    (event : Finset (Fin logical → Bool)) :
    measureProb v (univ.filter (fun z => z ∘ E ∈ event)) = measureProb ψ event := by
  classical
  unfold measureProb
  rw [sum_filter]
  calc
    _ = ∑ i : (Fin logical → Bool) × Spare E,
        if i.1 ∈ event then ‖ψ.ofLp i.1‖ ^ 2 * ‖spare i.2‖ ^ 2 else 0 := by
      apply Fintype.sum_equiv (splitEquiv E)
      intro z
      simp only [dec, norm_mul, mul_pow, splitEquiv_apply_fst, splitEquiv_apply_snd]
      rfl
    _ = ∑ i, if i ∈ event then ‖ψ.ofLp i‖ ^ 2 else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      by_cases hit : i ∈ event
      · simp only [hit, ite_true]
        rw [← mul_sum, unit, mul_one]
      · simp [hit]
    _ = _ := by
      rw [← sum_filter, show univ.filter (· ∈ event) = event by ext i; simp]

open LocalUC in
/-- For a fixed classical preparation, the whole batch produces the same
unit private factor for all input vectors, including all reference slices. -/
theorem batchProgram_common_factor {O : Oracle} (A : Controller O)
    (cap : ℕ → ℕ) (n chosen : ℕ)
    (bounded : ∀ i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (admitted : chosen < candidateCount A n)
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (x : Fin (batchWidth A cap n) → Bool) (ready : BatchReady A cap n chosen x) :
    let E := batchSourceBlock A cap n chosen bounded admitted
    let V := (OracleCircuit.toCircuit (A.circuit.description n chosen).width H
      (A.circuit.description n chosen).instructions).eval
    let W := (OracleCircuit.toCircuit (batchWidth A cap n) H (batchProgram A cap n)).eval
    ∃ spare : Spare E → ℂ, (∑ d, ‖spare d‖ ^ 2) = 1 ∧
      ∀ ψ z, (W (embedState E x ψ)).ofLp z =
        (V ψ).ofLp (z ∘ E) * spare (z ∘ Subtype.val) := by
  dsimp only
  let E := batchSourceBlock A cap n chosen bounded admitted
  let V := (OracleCircuit.toCircuit (A.circuit.description n chosen).width H
    (A.circuit.description n chosen).instructions).eval
  let W := (OracleCircuit.toCircuit (batchWidth A cap n) H (batchProgram A cap n)).eval
  let T := W.toLinearMap.comp ((embedState E x).toLinearMap.comp V.symm.toLinearMap)
  have hh (ψ : Qubits (A.circuit.description n chosen).width) : T ψ ∈
      Retains E (BatchReady A cap n chosen) ψ := by
    have r := batchProgram_retains A cap n chosen bounded admitted H (V.symm ψ)
      (embedState E x (V.symm ψ)) (Retains.embed_mem ready)
    change W (embedState E x (V.symm ψ)) ∈ Retains E _ (V (V.symm ψ)) at r
    rw [V.apply_symm_apply] at r
    exact r
  obtain ⟨spare,hsp⟩ := Retains.common_factor T hh
  have factor (ψ : Qubits (A.circuit.description n chosen).width) (z : Fin (batchWidth A cap n) → Bool) :
      (W (embedState E x ψ)).ofLp z = (V ψ).ofLp (z ∘ E) * spare (z ∘ Subtype.val) := by
    have h := hsp (V ψ) z
    change (W (embedState E x (V.symm (V ψ)))).ofLp z = _ at h
    rwa [V.symm_apply_apply] at h
  refine ⟨spare, ?_, factor⟩
  let ψ : Qubits (A.circuit.description n chosen).width := ket (fun _ => false)
  have norm := factor_norm_sq (factor ψ)
  rw [W.norm_map, (embedState E x).norm_map, V.norm_map] at norm
  simpa [ψ, norm_ket] using norm.symm

end EchoOT.NativeImplementation
