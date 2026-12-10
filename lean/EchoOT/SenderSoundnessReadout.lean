module

public import EchoOT.SenderSoundness

/-!
# Isometric readout of the corrupt-sender replay

Retain measured histories and independent tape draws in orthogonal subspaces.
The same event gives the staged score on the original vector or any residual.
-/

public section

namespace EchoOT.SenderSoundness

open Cslib.Quantum Finset
open scoped BigOperators Classical

namespace Readout

section Inclusion

variable {X : Type} [Fintype X] {Y : X → Type} [∀ x, Fintype (Y x)]

private noncomputable def coordinate (x : X) (ψ : EuclideanSpace ℂ (Y x)) (j : Sigma Y) : ℂ :=
  if h : j.1 = x then ψ (h ▸ j.2) else 0

/-- Include one conditional output space in a common orthogonal sum. -/
noncomputable def embed (x : X) :
    EuclideanSpace ℂ (Y x) →ₗᵢ[ℂ] EuclideanSpace ℂ (Sigma Y) where
  toFun ψ := WithLp.toLp 2 (coordinate x ψ)
  map_add' p q := by
    ext i
    by_cases h : i.1 = x <;> simp [coordinate, h]
  map_smul' a p := by
    ext i
    by_cases h : i.1 = x <;> simp [coordinate, h]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    rw [sum_eq_single x]
    · simp [coordinate]
    · intro j _ different
      simp [coordinate, different]
    · simp

theorem embed_event (x : X) (ψ : EuclideanSpace ℂ (Y x)) (event : Finset (Y x)) :
    measureProb (embed x ψ) (event.map (Function.Embedding.sigmaMk (β := Y) x)) =
      measureProb ψ event := by
  simp [measureProb, embed, coordinate, Function.Embedding.sigmaMk]

end Inclusion

structure Packed (W : Type) [Fintype W] where
  output : Type
  finite : Fintype output
  post : letI := finite; EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ output
  event : Finset output

variable {W : Type} [Fintype W]

noncomputable def Packed.accept (r : Packed W) (ψ : EuclideanSpace ℂ W) : ℝ :=
  letI := r.finite
  measureProb (r.post ψ) r.event

set_option maxHeartbeats 1000000 in
/-- Retain a measured label and apply the corresponding finite readout. -/
noncomputable def Packed.bind {X : Type} [Fintype X]
    (head : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W))
    (next : X → Packed W) : Packed W :=
  let output := fun x : X => (next x).output
  letI : ∀ x, Fintype (output x) := fun x => (next x).finite
  let post (x : X) : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Sigma output) :=
    (embed (Y := output) x).comp (next x).post
  { output := X × Sigma output
    finite := inferInstance
    post := (InteractionReadout.recordIso post).comp head
    event := univ.filter (fun xo => xo.2 ∈
      (next xo.1).event.map (Function.Embedding.sigmaMk (β := fun x => (next x).output) xo.1)) }

theorem Packed.bind_accept {X : Type} [Fintype X]
    (head : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W))
    (next : X → Packed W) (ψ : EuclideanSpace ℂ W) :
    (Packed.bind head next).accept ψ =
      ∑ x, (next x).accept (ClassicalPort.residual x (head ψ)) := by
  let output := fun x : X => (next x).output
  let _ : ∀ x, Fintype (output x) := fun x => (next x).finite
  let post (x : X) : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Sigma output) :=
    (embed (Y := output) x).comp (next x).post
  unfold Packed.bind Packed.accept
  exact (ClassicalPort.recorded_event post (head ψ) (fun x =>
    (next x).event.map (Function.Embedding.sigmaMk (β := fun x => (next x).output) x))).trans
    (sum_congr rfl fun x _ => embed_event (Y := output) x _ _)

private noncomputable def coinScale {X : Type} (law : PMF X) (x : X) : ℂ :=
  (Real.sqrt (law x).toReal : ℝ)

private theorem coinScale_norm {X : Type} (law : PMF X) (x : X) :
    ‖coinScale law x‖ ^ 2 = (law x).toReal := by
  rw [coinScale, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ENNReal.toReal_nonneg]

private noncomputable def sampleIso {X : Type} [Fintype X] (law : PMF X) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W) where
  toFun ψ := WithLp.toLp 2 fun xz => coinScale law xz.1 * ψ xz.2
  map_add' p q := by ext ⟨x, z⟩; simp [mul_add]
  map_smul' a ψ := by ext ⟨x, z⟩; simp [mul_left_comm]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    calc
      _ = ∑ x, (law x).toReal * ‖ψ‖ ^ 2 := by
        apply sum_congr rfl
        intro x _
        change (∑ z, ‖coinScale law x * ψ z‖ ^ 2) = (law x).toReal * ‖ψ‖ ^ 2
        simp only [norm_mul, mul_pow, coinScale_norm, EuclideanSpace.norm_sq_eq, mul_sum]
      _ = _ := ProofInterface.average_const law _

private theorem sampleIso_residual {X : Type} [Fintype X] (law : PMF X) (x : X)
    (ψ : EuclideanSpace ℂ W) :
    ClassicalPort.residual x (sampleIso law ψ) = coinScale law x • ψ := by
  ext z
  rfl

section Tail

variable {A Z : Type} {w : ℕ} [Fintype A] [Fintype Z]

/-- Record every observed and sampled label. The isometry selects the same terminal
event as the original staged continuation. -/
noncomputable def compile (H : A → BitVec w) :
    AdaptiveProof.Tail A Z w → Packed (MeasuredQueries.Basis A w Z)
  | .terminal event => ⟨_, inferInstance, LinearIsometry.id, event⟩
  | .observe (outcomes := _) schedule next =>
    Packed.bind (MeasuredQueries.readout schedule H) (fun x => compile H (next x))
  | .sample (coins := _) law next =>
    Packed.bind (sampleIso law) (fun x => compile H (next x))

theorem compile_accept (H : A → BitVec w) (tail : AdaptiveProof.Tail A Z w)
    (ψ : Hybrid.Registers A w Z) : (compile H tail).accept ψ = tail.score H ψ := by
  induction tail generalizing ψ with
  | terminal event => rfl
  | observe p next ih =>
    rw [compile, Packed.bind_accept]
    refine sum_congr rfl fun x _ => ?_
    have coordinate : ClassicalPort.residual x (MeasuredQueries.readout p H ψ) =
        MeasuredQueries.branch H ψ p x := MeasuredQueries.readout_residual p H ψ x
    rw [coordinate, ih]
  | sample law next ih =>
    rw [compile, Packed.bind_accept]
    refine sum_congr rfl fun x _ => ?_
    rw [sampleIso_residual, ih, tail_score_smul, coinScale_norm]

end Tail

section Programmed

open SenderProgramming (Flight Continuation)

variable {K Q V Z M J : Type} {w : ℕ}
variable [Fintype K] [Fintype Q] [Fintype V] [Fintype Z] [Fintype M] [Fintype J]
variable [DecidableEq K] [DecidableEq Q]

def flightEquiv : Flight K ≃ Option (Bool × Option (Real.Branches K)) where
  toFun
    | .waiting => none
    | .abort b => some (b, none)
    | .sent b t => some (b, some t)
  invFun
    | none => .waiting
    | some (b, none) => .abort b
    | some (b, some t) => .sent b t
  left_inv := by intro f; cases f <;> rfl
  right_inv := by
    intro f
    cases f with
    | none => rfl
    | some o =>
      obtain ⟨b, t⟩ := o
      cases t <;> rfl

local instance : Fintype (Flight K) :=
  Fintype.ofEquiv (Option (Bool × Option (Real.Branches K))) flightEquiv.symm

abbrev Family (K Q V Z M J : Type) (w : ℕ) [Fintype K] [Fintype Q] [Fintype Z] :=
  J → ProofInterface.Tables K Q V → M → Flight K → AdaptiveProof.Tail (Address K Q) Z w

abbrev Index (K Q V M J : Type) := J × ProofInterface.Tables K Q V × M × Flight K

variable (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w) (family : Family K Q V Z M J w)

noncomputable def readout (i : Index K Q V M J) :
    Packed (MeasuredQueries.Basis (Address K Q) w Z) :=
  compile (i.2.1.encode mrCode proofCode) (family i.1 i.2.1 i.2.2.1 i.2.2.2)

/-- The readout uses a single finite outcome type across all sampled parameters,
histories and tables. The orthogonal labels have no public output port. -/
abbrev Outcome := Σ i, (readout mrCode proofCode family i).output

noncomputable instance outcomeFintype : Fintype (Outcome mrCode proofCode family) :=
  letI : ∀ i, Fintype ((readout mrCode proofCode family i).output) :=
    fun i => (readout mrCode proofCode family i).finite
  inferInstanceAs (Fintype (Sigma fun i => (readout mrCode proofCode family i).output))

noncomputable def programmedContinuation (j : J) :
    Continuation K Q V Z M (Outcome mrCode proofCode family) w :=
  letI : ∀ i, Fintype ((readout mrCode proofCode family i).output) :=
    fun i => (readout mrCode proofCode family i).finite
  { post := fun H m flight =>
      let i : Index K Q V M J := (j, H, m, flight)
      (embed (Y := fun j => (readout mrCode proofCode family j).output) i).comp
        (readout mrCode proofCode family i).post
    event := fun H m flight =>
      let i : Index K Q V M J := (j, H, m, flight)
      (readout mrCode proofCode family i).event.map
        (Function.Embedding.sigmaMk (β := fun i => (readout mrCode proofCode family i).output) i) }

theorem programmedContinuation_accept (j : J) (H : ProofInterface.Tables K Q V) (m : M)
    (flight : Flight K) (ψ : Workspace K Q Z w) :
    (programmedContinuation mrCode proofCode family j).accept H m flight ψ =
      (family j H m flight).score (H.encode mrCode proofCode) ψ := by
  let _ : ∀ i, Fintype ((readout mrCode proofCode family i).output) :=
    fun i => (readout mrCode proofCode family i).finite
  let i : Index K Q V M J := (j, H, m, flight)
  calc
    _ = (readout mrCode proofCode family i).accept ψ :=
      embed_event (Y := fun j => (readout mrCode proofCode family j).output) i _ _
    _ = _ := compile_accept _ _ _

end Programmed

end Readout

end EchoOT.SenderSoundness
