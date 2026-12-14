module

public import EchoOT.NativeQuantumTape
public import EchoOT.NativeImplementationFactor
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic

/-! Independent sampling preserves the outside state, including its
relative phases. This is an exact physical gate statement on the real
native sampler placement, before a role consumes a tape word. -/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Finset
open scoped BigOperators

@[expose] noncomputable def joinTape {small large : ℕ} (E : Fin small ↪ Fin large)
    (v : EuclideanSpace ℂ (Spare E)) (tape : Qubits small) : Qubits large :=
  WithLp.toLp 2 fun z => tape.ofLp (z ∘ E) * v.ofLp (z ∘ Subtype.val)

private theorem off_eq {small large : ℕ} (E : Fin small ↪ Fin large)
    (a b : Fin large → Bool) :
    AgreeOff E a b ↔ (a ∘ Subtype.val : Spare E) = b ∘ Subtype.val := by
  constructor
  · intro same
    funext j
    exact same j.val fun i h => j.property ⟨i,h⟩
  · intro same j absent
    exact congrFun same ⟨j,fun ⟨i,h⟩ => absent i h⟩

private theorem joinTape_expand {small large : ℕ} (E : Fin small ↪ Fin large)
    (v : EuclideanSpace ℂ (Spare E)) (tape : Qubits small) :
    joinTape E v tape = ∑ d : Spare E,
      v.ofLp d • embedState E ((splitEquiv E).symm ((fun _ => false),d)) tape := by
  classical
  ext z
  simp only [joinTape, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply, off_eq]
  have off (d : Spare E) : (splitEquiv E).symm ((fun _ => false),d) ∘ Subtype.val = d :=
    congrArg Prod.snd ((splitEquiv E).apply_symm_apply ((fun _ => false),d))
  simp only [off]
  rw [sum_eq_single (z ∘ Subtype.val)]
  · simp [mul_comm]
  · intro d _ different
    simp [Ne.symm different]
  · simp

/-- The actual shifted sampler gates tensor with the identity on the
outside register. The outside state may be arbitrarily entangled within
that register and is held unchanged for every tape computation. -/
theorem sampleCodes_factor {small large offset a b q v : ℕ}
    (fits : offset + small ≤ large) (codes : OracleCircuit)
    (valid : ∀ g ∈ codes, g.WellFormed a b small)
    (H : (Fin q → Bool) → Fin v → Bool) :
    let E := blockEmb offset fits
    ∀ (ψ : EuclideanSpace ℂ (Spare E)) (tape : Qubits small),
    (OracleCircuit.toCircuit large H (sampleCodes offset codes)).eval (joinTape E ψ tape) =
      joinTape E ψ ((OracleCircuit.toCircuit small
        (fun (_ : Fin a → Bool) (_ : Fin b) => false) codes).eval tape) := by
  dsimp only
  intro ψ tape
  classical
  rw [joinTape_expand, map_sum, joinTape_expand]
  apply sum_congr rfl
  intro d _
  rw [map_smul, sampleCodes_embed fits codes valid]

theorem joinTape_weight {small large : ℕ} (E : Fin small ↪ Fin large)
    (v : EuclideanSpace ℂ (Spare E)) (tape : Qubits small) (good : Finset (Fin small → Bool)) :
    measureProb (joinTape E v tape) (univ.filter fun z => z ∘ E ∈ good) =
      measureProb tape good * ‖v‖ ^ 2 := by
  classical
  unfold measureProb
  rw [EuclideanSpace.norm_sq_eq, sum_filter]
  calc
    _ = ∑ x : (Fin small → Bool) × Spare E,
        if x.1 ∈ good then ‖tape.ofLp x.1‖ ^ 2 * ‖v.ofLp x.2‖ ^ 2 else 0 := by
      apply Fintype.sum_equiv (splitEquiv E)
      intro z
      simp only [joinTape, WithLp.ofLp_toLp, norm_mul, mul_pow,
        splitEquiv_apply_fst, splitEquiv_apply_snd]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      conv_rhs => rw [← show univ.filter (· ∈ good) = good by ext j; simp, sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases mem : a ∈ good <;> simp [mem, ← mul_sum]

namespace SamplerPlacement

variable {F S : UniformOracleCircuitFamily} (P : SamplerPlacement F S)

/-- The physical tape window can be initialized independently of the
entangled advice. Its live-table gate stage implements the supplied
sampler's original execution against the constant zero table. -/
theorem run_slot (n l : ℕ) :
    let s := P.source ⟨n,l⟩
    let d := S.description s.securityParameter s.classicalInputLength
    let f := F.description n l
    let E := blockEmb (P.offset ⟨n,l⟩) (P.fits n l)
    ∀ (H : (Fin f.queryWidth → Bool) → Fin f.responseWidth → Bool)
      (v : EuclideanSpace ℂ (Spare E)) (tape : Qubits d.width),
      (OracleCircuit.toCircuit f.width H (P.codes n l)).eval (joinTape E v tape) =
        joinTape E v ((OracleCircuit.toCircuit d.width
          (fun (_ : Fin d.queryWidth → Bool) (_ : Fin d.responseWidth) => false) d.instructions).eval tape) := by
  dsimp only
  intro H v tape
  exact sampleCodes_factor (P.fits n l) _ (S.wellFormed ..).instructions H v tape

end SamplerPlacement

end EchoOT.NativeImplementation

