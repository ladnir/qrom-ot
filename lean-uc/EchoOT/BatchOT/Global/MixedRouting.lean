import EchoOT.BatchOT.Global.Scheduled

/-! # Lifting a routing identity from amplitudes to mixed device states -/
noncomputable section
namespace EchoOT.BatchOT.Global.MixedRouting

open Matrix Cslib.Quantum

variable {Phys Pub : Type} [Fintype Phys] [Fintype Pub] [DecidableEq Pub]

/-- Add scratch to a public amplitude by reading its public coordinates and
multiplying by the amplitude of its scratch coordinates. -/
def embedding (read : Phys → Pub) (weight : Phys → ℂ) : Matrix Phys Pub ℂ :=
  fun x y => if read x = y then weight x else 0

omit [Fintype Phys] in
theorem embedding_mulVec (read : Phys → Pub) (weight : Phys → ℂ) (ψ : Pub → ℂ) :
    embedding read weight *ᵥ ψ = fun x => weight x * ψ (read x) := by
  classical
  funext x
  simp [embedding, Matrix.mulVec, dotProduct, ite_mul]

/-- Agreement on every prepared amplitude implies the same conjugation for
an arbitrary joint density, including a mixed state entangled with a reference. -/
theorem density_of_action (E : Matrix Phys Pub ℂ) (U : Matrix Phys Phys ℂ)
    (V : Matrix Pub Pub ℂ) (action : ∀ ψ : Pub → ℂ, U *ᵥ (E *ᵥ ψ) = E *ᵥ (V *ᵥ ψ))
    (ρ : Matrix Pub Pub ℂ) : densityConj U (densityConj E ρ) =
      densityConj E (densityConj V ρ) := by
  have h : U * E = E * V := by
    ext i j
    have v := congrFun (action (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at v
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using v
  rw [← densityConj_mul, h, densityConj_mul]

end EchoOT.BatchOT.Global.MixedRouting
