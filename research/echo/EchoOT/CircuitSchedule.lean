module

public import EchoOT.CircuitPort
public import EchoOT.InteractionReadout
public import EchoOT.MeasuredQueries
import all EchoOT.Hybrid

/-!
# Native oracle circuit instructions in a measured schedule

Relabel the native query prefix as a raw address and an XOR target. The
remaining wires and the inaccessible reference retain their amplitudes.
An elementary instruction is a local isometry. Each oracle instruction
uses one coherent slot. The intermediate labels are all `Unit`.
-/

public section

namespace EchoOT.CircuitSchedule

open Cslib.Quantum Hybrid MeasuredQueries

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Wire number `i` is bit `i` of the XOR target, counted from the least significant bit. -/
@[expose] def responseEquiv (b : ℕ) : Bits b ≃ BitVec b where
  toFun x := (BitVec.ofBoolListLE (List.ofFn x)).cast List.length_ofFn
  invFun x i := x.getLsbD i
  left_inv x := by
    funext i
    change ((BitVec.ofBoolListLE (List.ofFn x)).cast _).getLsbD ↑i = x i
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]
  right_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change ((BitVec.ofBoolListLE (List.ofFn (fun j : Fin b => x.getLsbD j))).cast _).getLsbD i = _
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi, dite_eq_left, Option.getD_some]

@[simp] theorem responseEquiv_symm_xor {b : ℕ} (x y : BitVec b) :
    (responseEquiv b).symm (x ^^^ y) = (responseEquiv b).symm x + (responseEquiv b).symm y := by
  funext i
  change (x ^^^ y).getLsbD i = Bool.xor (x.getLsbD i) (y.getLsbD i)
  exact BitVec.getLsbD_xor

variable {a b m : ℕ} {R : Type} [Fintype R]

abbrev Spare (wire : Fin (a + b) ↪ Fin m) := {j // ¬ ∃ i, wire i = j} → Bool
abbrev RawWorkspace (wire : Fin (a + b) ↪ Fin m) (R : Type) := R × Spare wire

/-- Apply an isometry independently in each reference slice without measuring that reference. -/
@[expose] noncomputable def joint {U V : Type} [Fintype U] [Fintype V]
    (f : EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (R × U) →ₗᵢ[ℂ] EuclideanSpace ℂ (R × V) :=
  InteractionReadout.recordIso (fun _ : R => f)

@[simp] theorem joint_slice {U V : Type} [Fintype U] [Fintype V]
    (f : EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V) (ψ : EuclideanSpace ℂ (R × U))
    (r : R) : ClassicalPort.residual r (joint f ψ) = f (ClassicalPort.residual r ψ) := by
  ext i
  rfl

@[expose] noncomputable def layout (wire : Fin (a + b) ↪ Fin m) :
    R × Bits m ≃ Basis (Bits a) b (RawWorkspace wire R) :=
  ((Equiv.refl R).prodCongr (queryRegisters wire)).trans
    ⟨fun (r,x,y,z) => ((x,responseEquiv b y),r,z),
      fun ((x,y),r,z) => (r,x,(responseEquiv b).symm y,z),
      fun ⟨_,_,_,_⟩ => by simp, fun ⟨⟨_,_⟩,_,_⟩ => by simp⟩

@[expose] noncomputable def relabel (wire : Fin (a + b) ↪ Fin m) :
    EuclideanSpace ℂ (R × Bits m) ≃ₗᵢ[ℂ] Registers (Bits a) b (RawWorkspace wire R) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (layout wire)

@[simp] theorem relabel_apply (wire : Fin (a + b) ↪ Fin m)
    (ψ : EuclideanSpace ℂ (R × Bits m)) (x : Bits a) (y : BitVec b) (r : R) (z : Spare wire) :
    relabel wire ψ ((x,y),r,z) = ψ (r,(queryRegisters wire).symm (x,(responseEquiv b).symm y,z)) :=
  rfl

theorem query_apply {A Z : Type} [Fintype A] [Fintype Z] (H : A → BitVec b)
    (ψ : Registers A b Z) (x : A) (y : BitVec b) (z : Z) :
    queryGate H ψ ((x,y),z) = ψ ((x,y ^^^ H x),z) := by
  simpa only [Hybrid.amplitudes, QueryAmplitude.applyQuery_at] using
    congrFun (congrFun (congrFun (Hybrid.amplitudes_queryGate H ψ) x) y) z

/-- The schedule's XOR slot is the native placed query on every joint amplitude. -/
theorem query_relabel (wire : Fin (a + b) ↪ Fin m) (H : Bits a → BitVec b)
    (ψ : EuclideanSpace ℂ (R × Bits m)) :
    queryGate H (relabel wire ψ) =
      relabel wire (joint (xorQuery (fun x => (responseEquiv b).symm (H x)) wire).eval.toLinearIsometry ψ) := by
  ext ⟨⟨x,y⟩,r,z⟩
  rw [query_apply, relabel_apply, relabel_apply, responseEquiv_symm_xor]
  let target := (responseEquiv b).symm y
  let nativeH := fun x => (responseEquiv b).symm (H x)
  let unused := (queryRegisters wire).symm (x,target,z)
  change ψ (r,(queryRegisters wire).symm (x,target + nativeH x,z)) =
    (ClassicalPort.residual r (joint (xorQuery nativeH wire).eval.toLinearIsometry ψ)) unused
  rw [joint_slice]
  exact (xorQuery_eval_apply nativeH wire (ClassicalPort.residual r ψ) x target z).symm

section InstructionList

/-- The terminal history keeps the incoming history and one trivial label per instruction. -/
@[expose] def Trace (T : Type) : Nat → Type
  | 0 => T
  | d + 1 => Trace (T × Unit) d

instance traceFintype (T : Type) [Fintype T] (d : Nat) : Fintype (Trace T d) := by
  induction d generalizing T with
  | zero => exact inferInstanceAs (Fintype T)
  | succ d ih => exact ih (T × Unit)

@[expose] def trace {T : Type} (t : T) : (d : Nat) → Trace T d
  | 0 => t
  | d + 1 => trace (t, ()) d

noncomputable def keep {W : Type} [Fintype W]
    (g : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ W) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Unit × W) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.uniqueProd W Unit).symm).toLinearIsometry.comp g

private theorem keep_residual {W : Type} [Fintype W]
    (g : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ W) (ψ : EuclideanSpace ℂ W) :
    ClassicalPort.residual () (keep g ψ) = g ψ := by
  ext i
  rfl

variable (fit : a + b ≤ m)

abbrev Wire := Fin.castLEEmb fit
abbrev Work := RawWorkspace (Wire fit) R
abbrev Sched (T : Type) [Fintype T] := Schedule (Bits a) b (Work (R := R) fit) T

noncomputable def placed : Option (PlacedGate m) →
    Registers (Bits a) b (Work (R := R) fit) →ₗᵢ[ℂ] Registers (Bits a) b (Work (R := R) fit)
  | none => LinearIsometry.id
  | some op => (relabel (Wire fit)).toLinearIsometry.comp
    ((joint op.eval.toLinearIsometry).comp (relabel (Wire fit)).symm.toLinearIsometry)

noncomputable def elementary (g : PhaseGateCode) :
    Registers (Bits a) b (Work (R := R) fit) →ₗᵢ[ℂ] Registers (Bits a) b (Work (R := R) fit) :=
  placed fit (g.toPlacedGate? m)

noncomputable def instruction {T : Type} [Fintype T] (prior : Sched (R := R) fit T) :
    OracleGateCode → Sched (R := R) fit (T × Unit)
  | .gate g => .localStep prior (fun _ => keep (elementary fit g))
  | .query => .slot prior (fun _ => LinearIsometry.id) (fun _ => keep LinearIsometry.id)

/-- Extend a measured schedule by the native instructions. Invalid elementary instructions
have the identity semantics of the pinned circuit interpreter. -/
@[expose] noncomputable def append {T : Type} [Fintype T] (prior : Sched (R := R) fit T) :
    (codes : OracleCircuit) → Sched (R := R) fit (Trace T codes.length)
  | [] => prior
  | g :: rest => append (instruction fit prior g) rest

theorem append_queries {T : Type} [Fintype T] (prior : Sched (R := R) fit T) (codes : OracleCircuit) :
    MeasuredQueries.queries (append fit prior codes) = MeasuredQueries.queries prior + codes.queryCount := by
  induction codes generalizing T with
  | nil => simp only [append, OracleCircuit.queryCount, List.countP_nil, Nat.add_zero]; rfl
  | cons g rest ih =>
    change queries (append fit (instruction fit prior g) rest) = _
    rw [ih (instruction fit prior g)]
    cases g with
    | gate g => simp [instruction, MeasuredQueries.queries, OracleCircuit.queryCount, OracleGateCode.isQuery]
    | query =>
      change queries prior + 1 + OracleCircuit.queryCount rest =
        queries prior + OracleCircuit.queryCount (.query :: rest)
      have count : OracleCircuit.queryCount (.query :: rest) = OracleCircuit.queryCount rest + 1 :=
        List.countP_cons_of_pos rfl
      rw [count]
      omega

private theorem instruction_slice {T : Type} [Fintype T] (prior : Sched (R := R) fit T)
    (code : OracleGateCode) (H : Bits a → BitVec b) (ψ : Registers (Bits a) b (Work (R := R) fit))
    (t : T) (r : R) :
    ClassicalPort.residual r ((relabel (Wire fit)).symm
      (MeasuredQueries.branch H ψ (instruction fit prior code) (t, ()))) =
      (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) [code]).eval
        (ClassicalPort.residual r ((relabel (Wire fit)).symm (MeasuredQueries.branch H ψ prior t))) := by
  cases code with
  | gate g =>
    cases h : g.toPlacedGate? m with
    | none => simp [instruction, MeasuredQueries.branch, keep_residual, elementary, placed, h,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?]
    | some op => simp [instruction, MeasuredQueries.branch, keep_residual, elementary, placed, h,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?]
  | query =>
    simp only [instruction, MeasuredQueries.branch, keep_residual, LinearIsometry.id_apply]
    let v := MeasuredQueries.branch H ψ prior t
    have relabeled : queryGate H v = relabel (Wire fit)
        (joint (xorQuery (fun x => (responseEquiv b).symm (H x)) (Wire fit)).eval.toLinearIsometry
          ((relabel (Wire fit)).symm v)) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        query_relabel (Wire fit) H ((relabel (Wire fit)).symm v)
    change ClassicalPort.residual r ((relabel (Wire fit)).symm (queryGate H v)) = _
    rw [relabeled, LinearIsometryEquiv.symm_apply_apply, joint_slice]
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, fit, Wire, v]

/-- On each inaccessible reference slice, the lowered branch is exactly the native circuit
evaluation on the incoming residual state. The table enters only through the charged slots. -/
theorem append_slice {T : Type} [Fintype T] (prior : Sched (R := R) fit T) (codes : OracleCircuit)
    (H : Bits a → BitVec b) (ψ : Registers (Bits a) b (Work (R := R) fit)) (t : T) (r : R) :
    ClassicalPort.residual r ((relabel (Wire fit)).symm
      (MeasuredQueries.branch H ψ (append fit prior codes) (trace t codes.length))) =
      (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) codes).eval
        (ClassicalPort.residual r ((relabel (Wire fit)).symm (MeasuredQueries.branch H ψ prior t))) := by
  induction codes generalizing T with
  | nil => simp only [append, OracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil]; rfl
  | cons g rest ih =>
    have splitCircuit : OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) (g :: rest) =
        OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) [g] ++
          OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) rest :=
      OracleCircuit.toCircuit_append _ [g] rest
    rw [splitCircuit, Circuit.eval_append]
    rw [← instruction_slice fit prior g H ψ t r]
    exact ih (instruction fit prior g) (t, ())

/-- The complete joint vector agrees with the native circuit, including phases across slices. -/
theorem append_branch {T : Type} [Fintype T] (prior : Sched (R := R) fit T) (codes : OracleCircuit)
    (H : Bits a → BitVec b) (ψ : Registers (Bits a) b (Work (R := R) fit)) (t : T) :
    MeasuredQueries.branch H ψ (append fit prior codes) (trace t codes.length) =
      relabel (Wire fit)
        (joint (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) codes).eval.toLinearIsometry
          ((relabel (Wire fit)).symm (MeasuredQueries.branch H ψ prior t))) := by
  apply (relabel (Wire fit)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext ⟨r,z⟩
  have h := (append_slice fit prior codes H ψ t r).trans (joint_slice
    (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) codes).eval.toLinearIsometry
    ((relabel (Wire fit)).symm (MeasuredQueries.branch H ψ prior t)) r).symm
  simpa only [ClassicalPort.residual_apply] using congrArg (fun u : Qubits m => u z) h

end InstructionList

section NativeActivation

variable (F : UniformOracleCircuitFamily) (n : ℕ) (word : List Bool)

abbrev nativeFit := (F.wellFormed n word.length).query_le
abbrev NativeWork := Work (R := R) (nativeFit F n word)
abbrev NativeAddress := Bits (CircuitPort.Description F n word).queryWidth
abbrev NativeRegisters := Registers (NativeAddress F n word)
  (CircuitPort.Description F n word).responseWidth (NativeWork (R := R) F n word)
abbrev NativeTrace := Trace Unit (CircuitPort.Description F n word).instructions.length

@[expose] def nativeTable (H : NativeAddress F n word → BitVec (CircuitPort.Description F n word).responseWidth) :
    CircuitPort.Table F n word :=
  fun x => (responseEquiv _).symm (H x)

/-- Initialize the encoded native input and retain the entire reference. -/
noncomputable def initial (ψ : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n word)) :
    NativeRegisters (R := R) F n word :=
  relabel (Wire (nativeFit F n word)) (joint (F.initialState n word) ψ)

noncomputable def native : Sched (R := R) (nativeFit F n word) (NativeTrace F n word) :=
  append (nativeFit F n word) .start (CircuitPort.Description F n word).instructions

theorem native_queries : MeasuredQueries.queries (native (R := R) F n word) =
    OracleCircuit.queryCount (CircuitPort.Description F n word).instructions := by
  rw [native, append_queries]
  simp only [MeasuredQueries.queries, zero_add]

/-- The full native run, including its classical input and quantum initialization. -/
theorem native_state
    (H : NativeAddress F n word → BitVec (CircuitPort.Description F n word).responseWidth)
    (ψ : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n word)) :
    MeasuredQueries.branch H (initial F n word ψ) (native (R := R) F n word) (trace () _) =
      relabel (Wire (nativeFit F n word)) (joint (F.run n word (nativeTable F n word H)) ψ) := by
  rw [native, append_branch]
  simp only [MeasuredQueries.branch, initial, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  ext ⟨r,z⟩
  have lhs := joint_slice
    (OracleCircuit.toCircuit (F.description n word.length).width
      (fun x => (responseEquiv (CircuitPort.Description F n word).responseWidth).symm (H x))
      (CircuitPort.Description F n word).instructions).eval.toLinearIsometry
      (joint (F.initialState n word) ψ) r
  have rhs := joint_slice (F.run n word (nativeTable F n word H)) ψ r
  rw [joint_slice (F.initialState n word) ψ r] at lhs
  rw [F.run_apply] at rhs
  simpa only [ClassicalPort.residual_apply] using
    congrArg (fun u : Qubits (CircuitPort.Description F n word).width => u z) (lhs.trans rhs.symm)

noncomputable def outputOrder :
    EuclideanSpace ℂ (R × Bits (CircuitPort.Description F n word).width) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (CircuitPort.Reply F n word × (R × CircuitPort.Workspace F n word)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (((Equiv.refl R).prodCongr (splitEquiv (CircuitPort.replyWires F n word))).trans
      ⟨fun (r,o,w) => (o,r,w), fun (o,r,w) => (r,o,w),
        fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩)

theorem outputOrder_residual
    (H : CircuitPort.Table F n word) (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n word))
    (o : CircuitPort.Reply F n word) :
    ClassicalPort.residual o (outputOrder F n word (joint (F.run n word H) v)) =
      CircuitPort.jointBranch F n word H o v := by
  ext ⟨r,z⟩
  rfl

/-- Emit the output prefix once, then embed its retained workspace in the next layout. -/
noncomputable def nativeMeasured
    (restore : CircuitPort.Reply F n word →
      EuclideanSpace ℂ (R × CircuitPort.Workspace F n word) →ₗᵢ[ℂ] NativeRegisters (R := R) F n word) :
    Sched (R := R) (nativeFit F n word) (NativeTrace F n word × CircuitPort.Reply F n word) :=
  .localStep (native F n word) fun _ =>
    (InteractionReadout.recordIso restore).comp ((outputOrder F n word).toLinearIsometry.comp
      (relabel (Wire (nativeFit F n word))).symm.toLinearIsometry)

theorem nativeMeasured_queries
    (restore : CircuitPort.Reply F n word →
      EuclideanSpace ℂ (R × CircuitPort.Workspace F n word) →ₗᵢ[ℂ] NativeRegisters (R := R) F n word) :
    MeasuredQueries.queries (nativeMeasured F n word restore) =
      OracleCircuit.queryCount (CircuitPort.Description F n word).instructions :=
  native_queries F n word

theorem recordIso_residual {Q U V : Type} [Fintype Q] [Fintype U] [Fintype V]
    (f : Q → EuclideanSpace ℂ U →ₗᵢ[ℂ] EuclideanSpace ℂ V) (v : EuclideanSpace ℂ (Q × U))
    (o : Q) : ClassicalPort.residual o (InteractionReadout.recordIso f v) =
      f o (ClassicalPort.residual o v) := by
  ext i
  rfl

theorem nativeMeasured_branch
    (restore : CircuitPort.Reply F n word →
      EuclideanSpace ℂ (R × CircuitPort.Workspace F n word) →ₗᵢ[ℂ] NativeRegisters (R := R) F n word)
    (H : NativeAddress F n word → BitVec (CircuitPort.Description F n word).responseWidth)
    (ψ : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n word)) (o : CircuitPort.Reply F n word) :
    MeasuredQueries.branch H (initial F n word ψ) (nativeMeasured F n word restore) (trace () _, o) =
      restore o (CircuitPort.jointBranch F n word (nativeTable F n word H) o ψ) := by
  simp only [nativeMeasured, MeasuredQueries.branch, native_state]
  let w := Wire (nativeFit F n word)
  let v := joint (F.run n word (nativeTable F n word H)) ψ
  change ClassicalPort.residual o (InteractionReadout.recordIso restore
    (outputOrder F n word ((relabel w).symm (relabel w v)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, recordIso_residual, outputOrder_residual]

end NativeActivation

end EchoOT.CircuitSchedule
