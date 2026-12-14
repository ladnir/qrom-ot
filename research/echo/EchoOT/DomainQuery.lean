module

public import EchoOT.InteractionReadout
public import EchoOT.MeasuredQueries
public import EchoOT.ReceiverPrefix
import all EchoOT.Hybrid

/-!
# Coherent session queries in the first-flight MR19 experiment

Condition on the independent proof table. One MR19 call implements a session query
even when its address is in superposition across the two domains. On an MR19 address,
swap the live answer with the scratch answer. On other addresses the scratch answer
is uniform in superposition, so the MR19 call has no effect on it.
-/

@[expose] public section
namespace EchoOT.DomainQuery
open InteractionReadout MeasuredQueries Cslib.Quantum
open scoped BigOperators Classical

variable {X D Z : Type} {w : ℕ} [Fintype X] [Fintype D] [Fintype Z] [DecidableEq X]
abbrev Logical (D Z : Type) (w : ℕ) := (D × BitVec w) × Z
abbrev Physical (X D Z : Type) (w : ℕ) := (X × BitVec w) × Logical D Z w
variable (dummy : X) (decode : D → Option X) (other : D → BitVec w)

def table (H : X → BitVec w) (d : D) : BitVec w :=
  match decode d with | some x => H x | none => other d

def arrange : Equiv.Perm (Physical X D Z w) :=
  let f := fun ((a,s),(d,y),z) => match decode d with
    | some x => ((Equiv.swap dummy x a,y),(d,s),z)
    | none => ((a,s),(d,y),z)
  have invol : Function.Involutive f := by
    rintro ⟨⟨a,s⟩,⟨d,y⟩,z⟩
    cases h : decode d <;> simp [f,h]
  ⟨f,f,invol,invol⟩

def fixedGate : Equiv.Perm (Physical X D Z w) :=
  let f := fun ((a,s),(d,y),z) => ((a,s),(d, y ^^^ (if (decode d).isNone then other d else 0)),z)
  have invol : Function.Involutive f := by
    rintro ⟨⟨a,s⟩,⟨d,y⟩,z⟩
    simp [f,BitVec.xor_assoc]
  ⟨f,f,invol,invol⟩

noncomputable def reindex {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V) :
    EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V where
  toFun ψ := WithLp.toLp 2 fun i => ψ (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

noncomputable def route := reindex (arrange (w := w) (Z := Z) dummy decode)
noncomputable def finish :=
  (reindex (fixedGate (Z := Z) decode other)).comp (route (w := w) (Z := Z) dummy decode)

/-- An ancillary address in the fixed basis state and a uniform ancillary answer.
A single scalar accounts for the normalization of all answer amplitudes. -/
noncomputable def attach {V : Type} (c : ℂ) (φ : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ ((X × BitVec w) × V) :=
  WithLp.toLp 2 fun ((a,_),v) => if a = dummy then c * φ v else 0

private theorem gate_apply {K W : Type} [Fintype K] [Fintype W] (H : K → BitVec w)
    (ψ : Hybrid.Registers K w W) (a : K) (y : BitVec w) (z : W) :
    Hybrid.queryGate H ψ ((a,y),z) = ψ ((a,y ^^^ H a),z) := by
  simpa only [Hybrid.amplitudes, QueryAmplitude.applyQuery_at] using
    congrFun (congrFun (congrFun (Hybrid.amplitudes_queryGate H ψ) a) y) z

private theorem signal (H : X → BitVec w) (c : ℂ)
    (ψ : Hybrid.Registers D w Z) :
    finish dummy decode other
      (Hybrid.queryGate H (route dummy decode (attach dummy c ψ))) =
    attach dummy c (Hybrid.queryGate (table decode other H) ψ) := by
  ext ⟨⟨a,s⟩,⟨d,y⟩,z⟩
  let k := arrange (Z := Z) (w := w) dummy decode
  let fixed := fixedGate (Z := Z) decode other
  change Hybrid.queryGate H (route dummy decode (attach dummy c ψ))
    (k (fixed ((a,s),(d,y),z))) = _
  cases hd : decode d with
  | none =>
    have idx : k (fixed ((a,s),(d,y),z)) = ((a,s),(d,y ^^^ other d),z) := by simp [k,fixed,arrange,fixedGate,hd]
    rw [idx,gate_apply]
    change (attach dummy c ψ) (k ((a,s ^^^ H a),(d,y ^^^ other d),z)) = _
    simp [k,arrange,hd,attach,gate_apply,table]
  | some x =>
    have idx : k (fixed ((a,s),(d,y),z)) = ((Equiv.swap dummy x a,y),(d,s),z) := by simp [k,fixed,arrange,fixedGate,hd]
    rw [idx,gate_apply]
    change (attach dummy c ψ) (k ((Equiv.swap dummy x a,y ^^^ H (Equiv.swap dummy x a)),(d,s),z)) = _
    by_cases ha : a = dummy <;> simp [k,arrange,hd,attach,gate_apply,table,ha]

noncomputable def liftOp {U V : Type} [Fintype U] [Fintype V]
    (f : EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V) :=
  recordIso (fun _ : X × BitVec w => f)

omit [Fintype X] in
private theorem slice_attach {V : Type} (c : ℂ) (φ : EuclideanSpace ℂ V) (r : X × BitVec w) :
    ClassicalPort.residual r (attach dummy c φ) = (if r.1 = dummy then c else 0) • φ := by
  ext v
  change (if r.1 = dummy then c * φ v else 0) = _
  by_cases h : r.1 = dummy <;> simp [h, PiLp.smul_apply]

private theorem lift_attach {U V : Type} [Fintype U] [Fintype V]
    (f : EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V) (c : ℂ) (ψ : EuclideanSpace ℂ U) :
    liftOp (w := w) (X := X) f (attach dummy c ψ) = attach dummy c (f ψ) := by
  ext ⟨r,v⟩
  change f (ClassicalPort.residual r (attach dummy c ψ)) v = _
  rw [slice_attach, map_smul]
  by_cases h : r.1 = dummy <;> simp [attach,h,PiLp.smul_apply]

noncomputable def liftEmit {O : Type} [Fintype O]
    (f : EuclideanSpace ℂ (Logical D Z w) →ₗᵢ[ℂ] EuclideanSpace ℂ (O × Logical D Z w)) :=
  (reindex (show ((X × BitVec w) × O × Logical D Z w) ≃ O × ((X × BitVec w) × Logical D Z w) from
    ⟨fun (r,o,v) => (o,r,v), fun (o,r,v) => (r,o,v), fun _ => rfl, fun _ => rfl⟩)).comp
    (liftOp (X := X) f)

private theorem emit_attach {O : Type} [Fintype O]
    (f : EuclideanSpace ℂ (Logical D Z w) →ₗᵢ[ℂ] EuclideanSpace ℂ (O × Logical D Z w))
    (o : O) (c : ℂ) (ψ : Hybrid.Registers D w Z) :
    ClassicalPort.residual o (liftEmit (X := X) f (attach dummy c ψ)) =
    attach dummy c (ClassicalPort.residual o (f ψ)) := by
  ext ⟨r,v⟩
  change liftOp f (attach dummy c ψ) (r,o,v) = _
  rw [lift_attach]
  rfl

noncomputable def lower {T : Type} [Fintype T] (p : Schedule D w Z T) :
    Schedule X w (Logical D Z w) T := by
  induction p with
  | start => exact .start
  | localStep p emit ih =>
    exact .localStep ih (fun t => liftEmit (D := D) (Z := Z) (X := X) (w := w) (emit t))
  | slot p prep emit ih =>
    exact .slot ih
      (fun t => (route (Z := Z) (w := w) dummy decode).comp (liftOp (prep t)))
      (fun t => (liftEmit (D := D) (Z := Z) (X := X) (w := w) (emit t)).comp (finish dummy decode other))

@[simp] theorem lower_localStep {T O : Type} [Fintype T] [Fintype O] (p : Schedule D w Z T)
    (emit : Interaction.Activation O T (Basis D w Z)) :
    lower dummy decode other (.localStep p emit) =
      .localStep (lower dummy decode other p) (fun t => liftEmit (emit t)) := rfl

@[simp] theorem lower_slot {T O : Type} [Fintype T] [Fintype O] (p : Schedule D w Z T)
    (prep : T → Hybrid.Registers D w Z →ₗᵢ[ℂ] Hybrid.Registers D w Z)
    (emit : Interaction.Activation O T (Basis D w Z)) :
    lower dummy decode other (.slot p prep emit) =
      .slot (lower dummy decode other p)
        (fun t => (route dummy decode).comp (liftOp (prep t)))
        (fun t => (liftEmit (emit t)).comp (finish dummy decode other)) := rfl

theorem queries_lower {T : Type} [Fintype T] (p : Schedule D w Z T) :
    queries (lower dummy decode other p) = queries p := by
  induction p <;> simp_all [lower,queries]

theorem branch_lower {T : Type} [Fintype T] (p : Schedule D w Z T)
    (H : X → BitVec w) (c : ℂ) (ψ : Hybrid.Registers D w Z) (t : T) :
    branch H (attach dummy c ψ) (lower dummy decode other p) t =
      attach dummy c (branch (table decode other H) ψ p t) := by
  induction p with
  | start => rfl
  | localStep p emit ih =>
    obtain ⟨t,o⟩ := t
    simp only [lower_localStep,branch,ih,emit_attach]
  | slot p prep emit ih =>
    obtain ⟨t,o⟩ := t
    simp only [lower_slot,branch,ih]
    let v := branch (table decode other H) ψ p t
    change ClassicalPort.residual o (liftEmit (emit t) (finish dummy decode other
      (Hybrid.queryGate H (route dummy decode (liftOp (prep t) (attach dummy c v)))))) = _
    rw [lift_attach, signal, emit_attach]

noncomputable def scale (w : ℕ) : ℂ := ((Real.sqrt (Fintype.card (BitVec w) : ℝ))⁻¹ : ℝ)

omit [DecidableEq X] in
theorem scale_factor (w : ℕ) : (Fintype.card (BitVec w) : ℝ) * ‖scale w‖ ^ 2 = 1 := by
  have hn : 0 < (Fintype.card (BitVec w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [scale, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']

theorem norm_attach {V : Type} [Fintype V] (φ : EuclideanSpace ℂ V) :
    ‖attach (w := w) dummy (scale w) φ‖ = ‖φ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ a : X, ∑ s : BitVec w, ∑ v : V, ‖if a = dummy then scale w * φ v else 0‖ ^ 2) = _
  simp only [apply_ite norm, norm_zero, norm_mul, mul_pow, ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_comm (‖scale w‖ ^ 2), scale_factor, one_mul]

end EchoOT.DomainQuery
