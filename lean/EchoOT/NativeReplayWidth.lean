module

public import EchoOT.CircuitSchedule
public import EchoOT.LocalUC
import all EchoOT.CircuitSchedule
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
import all CslibFrontier.Computability.Circuit.Quantum.Parallel

/-!
# Pad native activations to a fixed active width

Original wires retain their positions inside the larger register.
In particular all widened activations still query the same wire prefix.
Extra wires stay in the zero state throughout the widened execution.
-/

public section

namespace EchoOT.NativeReplayWidth

open Cslib Cslib.Quantum CircuitSchedule Hybrid MeasuredQueries Turing.MultiTapeTM

variable {a b m W : ℕ} {R : Type} [Fintype R]
variable (fit : a + b ≤ m) (wide : m ≤ W)

abbrev wireFit := fit.trans wide
abbrev PadWork := Work (R := R) (wireFit fit wide)
abbrev PadRegs := Registers (Bits a) b (PadWork (R := R) fit wide)
abbrev PadSchedule (T : Type) [Fintype T] := Sched (R := R) (wireFit fit wide) T

/-- Extend the native active register by clean zero wires, preserving the
whole joint state in each inactive reference row. -/
@[expose] noncomputable def embed :
    EuclideanSpace ℂ (R × Bits m) →ₗᵢ[ℂ] EuclideanSpace ℂ (R × Bits W) :=
  joint (embedState (Fin.castLEEmb wide) (fun _ => false))

/-- Read the zero-padding slice. On a widened activation this returns
the whole active state with its original reference. -/
noncomputable def project :
    EuclideanSpace ℂ (R × Bits W) →ₗ[ℂ] EuclideanSpace ℂ (R × Bits m) where
  toFun v := WithLp.toLp 2 fun (r,z) => v (r, glue (Fin.castLEEmb wide) z (fun _ => false))
  map_add' _ _ := by ext ⟨r,z⟩; rfl
  map_smul' _ _ := by ext ⟨r,z⟩; rfl

theorem project_embed (v : EuclideanSpace ℂ (R × Bits m)) :
    project wide (embed wide v) = v := by
  ext ⟨r,z⟩
  change (ClassicalPort.residual r (embed wide v)).ofLp (glue (Fin.castLEEmb wide) z (fun _ => false)) = _
  rw [embed, joint_slice, embedState_apply, ite_eq_left (agreeOff_glue _ _ _), glue_comp]
  rfl

private theorem wider_query (H : Bits a → Bits b) :
    (xorQuery H (Fin.castLEEmb fit)).mapWires (Fin.castLEEmb wide) =
      xorQuery H (Fin.castLEEmb (wireFit fit wide)) := by
  unfold xorQuery PlacedGate.mapWires
  rfl

/-- The widened interpretation keeps the elementary instruction on its
original wires, and its coherent query still uses the common prefix. -/
noncomputable def instruction {T : Type} [Fintype T] (p : PadSchedule (R := R) fit wide T) :
    OracleGateCode → PadSchedule (R := R) fit wide (T × Unit)
  | .gate g => .localStep p fun _ =>
    keep (placed (wireFit fit wide) ((g.toPlacedGate? m).map (PlacedGate.mapWires (Fin.castLEEmb wide))))
  | .query => .slot p (fun _ => LinearIsometry.id) (fun _ => keep LinearIsometry.id)

@[expose] noncomputable def append {T : Type} [Fintype T] (p : PadSchedule (R := R) fit wide T) :
    (codes : OracleCircuit) → PadSchedule (R := R) fit wide (Trace T codes.length)
  | [] => p
  | code :: rest => append (instruction fit wide p code) rest

theorem append_queries {T : Type} [Fintype T] (p : PadSchedule (R := R) fit wide T)
    (codes : OracleCircuit) :
    queries (append fit wide p codes) = queries p + codes.queryCount := by
  induction codes generalizing T with
  | nil => rfl
  | cons code rest ih =>
    change queries (append fit wide (instruction fit wide p code) rest) = _
    rw [ih]
    cases code with
    | gate g => simp [instruction, MeasuredQueries.queries, OracleCircuit.queryCount, OracleGateCode.isQuery]
    | query =>
      change queries p + 1 + OracleCircuit.queryCount rest =
        queries p + OracleCircuit.queryCount (.query :: rest)
      have count : OracleCircuit.queryCount (.query :: rest) = OracleCircuit.queryCount rest + 1 :=
        List.countP_cons_of_pos rfl
      rw [count]
      omega

private theorem instruction_slice {T : Type} [Fintype T] (p : PadSchedule (R := R) fit wide T)
    (code : OracleGateCode) (H : Bits a → BitVec b) (v : PadRegs (R := R) fit wide)
    (t : T) (r : R) :
    ClassicalPort.residual r ((relabel (Fin.castLEEmb (wireFit fit wide))).symm
      (branch H v (instruction fit wide p code) (t, ()))) =
      (Circuit.mapWires (Fin.castLEEmb wide)
        (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) [code])).eval
        (ClassicalPort.residual r ((relabel (Fin.castLEEmb (wireFit fit wide))).symm (branch H v p t))) := by
  cases code with
  | gate g =>
    cases h : g.toPlacedGate? m with
    | none =>
      simp [instruction, MeasuredQueries.branch, keep_residual, placed, h,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, Circuit.mapWires]
    | some op =>
      simp [instruction, MeasuredQueries.branch, keep_residual, placed, h,
        OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, Circuit.mapWires]
  | query =>
    simp only [instruction, MeasuredQueries.branch, keep_residual, LinearIsometry.id_apply]
    let u := branch H v p t
    let e := relabel (R := R) (Fin.castLEEmb (wireFit fit wide))
    have lowered : queryGate H u = e
        (joint (xorQuery (fun x => (responseEquiv b).symm (H x))
          (Fin.castLEEmb (wireFit fit wide))).eval.toLinearIsometry (e.symm u)) := by
      have rel := query_relabel (Fin.castLEEmb (wireFit fit wide)) H (e.symm u)
      change queryGate H (e (e.symm u)) = _ at rel
      rw [LinearIsometryEquiv.apply_symm_apply] at rel
      exact rel
    change ClassicalPort.residual r (e.symm (queryGate H u)) = _
    rw [lowered, LinearIsometryEquiv.symm_apply_apply, joint_slice]
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, fit, Circuit.mapWires, wider_query]
    rfl

/-- Padding is exact for every joint state. This includes superpositions
entangled with the other actor and the external reference. -/
theorem append_slice {T : Type} [Fintype T] (p : PadSchedule (R := R) fit wide T)
    (codes : OracleCircuit) (H : Bits a → BitVec b) (v : PadRegs (R := R) fit wide) (t : T) (r : R) :
    ClassicalPort.residual r ((relabel (Fin.castLEEmb (wireFit fit wide))).symm
      (branch H v (append fit wide p codes) (trace t codes.length))) =
      (Circuit.mapWires (Fin.castLEEmb wide)
        (OracleCircuit.toCircuit m (fun x => (responseEquiv b).symm (H x)) codes)).eval
        (ClassicalPort.residual r ((relabel (Fin.castLEEmb (wireFit fit wide))).symm (branch H v p t))) := by
  induction codes generalizing T with
  | nil => simp only [append, OracleCircuit.toCircuit, List.filterMap_nil, Circuit.mapWires,
      List.map_nil, Circuit.eval_nil]; rfl
  | cons code rest ih =>
    let raw := fun x => (responseEquiv b).symm (H x)
    have splitCircuit : OracleCircuit.toCircuit m raw (code :: rest) =
        OracleCircuit.toCircuit m raw [code] ++ OracleCircuit.toCircuit m raw rest :=
      OracleCircuit.toCircuit_append _ [code] rest
    have mapped : Circuit.mapWires (Fin.castLEEmb wide) (OracleCircuit.toCircuit m raw (code :: rest)) =
        Circuit.mapWires (Fin.castLEEmb wide) (OracleCircuit.toCircuit m raw [code]) ++
          Circuit.mapWires (Fin.castLEEmb wide) (OracleCircuit.toCircuit m raw rest) := by
      rw [splitCircuit, Circuit.mapWires, List.map_append]
      rfl
    rw [mapped, Circuit.eval_append]
    rw [← instruction_slice fit wide p code H v t r]
    exact ih (instruction fit wide p code) (t, ())

section Activation

variable (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool)
variable (cap : (CircuitPort.Description F n x).width ≤ W)

abbrev Width := (CircuitPort.Description F n x).width
abbrev PaddedWork := PadWork (R := R) (nativeFit F n x) cap
abbrev PaddedRegisters := PadRegs (R := R) (nativeFit F n x) cap

@[expose] noncomputable def initial (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) :
    PaddedRegisters (R := R) F n x cap :=
  relabel (Fin.castLEEmb (wireFit (nativeFit F n x) cap))
    (embed cap (joint (F.initialState n x) v))

noncomputable def native : PadSchedule (R := R) (nativeFit F n x) cap (NativeTrace F n x) :=
  append (nativeFit F n x) cap .start (CircuitPort.Description F n x).instructions

theorem native_queries : queries (native (R := R) F n x cap) =
    (CircuitPort.Description F n x).instructions.queryCount := by
  rw [native, append_queries]
  simp only [MeasuredQueries.queries, zero_add]

/-- The widened instruction schedule leaves a zero extension of the actual
native state on every row of the joint input. -/
theorem native_slice
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) (r : R) :
    ClassicalPort.residual r ((relabel (Fin.castLEEmb (wireFit (nativeFit F n x) cap))).symm
      (branch H (initial F n x cap v) (native (R := R) F n x cap) (trace () _))) =
      embedState (Fin.castLEEmb cap) (fun _ => false)
        (F.run n x (nativeTable F n x H) (ClassicalPort.residual r v)) := by
  rw [native, append_slice]
  simp only [MeasuredQueries.branch, initial, LinearIsometryEquiv.symm_apply_apply, embed, joint_slice]
  rw [Circuit.eval_mapWires_embedState, F.run_apply]
  rfl

theorem append_from_input {T : Type} [Fintype T]
    (prior : PadSchedule (R := R) (nativeFit F n x) cap T)
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (ψ : PaddedRegisters (R := R) F n x cap)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) (t : T)
    (state : branch H ψ prior t = initial F n x cap v) :
    (relabel (Fin.castLEEmb (wireFit (nativeFit F n x) cap))).symm
      (branch H ψ (append (nativeFit F n x) cap prior (CircuitPort.Description F n x).instructions)
        (trace t _)) = embed cap (joint (F.run n x (nativeTable F n x H)) v) := by
  ext ⟨r,z⟩
  have step := append_slice (nativeFit F n x) cap prior (CircuitPort.Description F n x).instructions H ψ t r
  rw [state] at step
  have same := native_slice F n x cap H v r
  rw [native, append_slice] at same
  change _ = _ at same
  have final := joint_slice (embedState (Fin.castLEEmb cap) (fun _ => false))
    (joint (F.run n x (nativeTable F n x H)) v) r
  rw [joint_slice (F.run n x (nativeTable F n x H)) v r] at final
  exact congrArg (fun u : Qubits W => u z) (step.trans (same.trans final.symm))

/-- With the initialization and final readout at the common width, the
measured command and its native residual agree on each complete branch. -/
theorem native_branch
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) (out : CircuitPort.Reply F n x) :
    let live := (relabel (Fin.castLEEmb (wireFit (nativeFit F n x) cap))).symm
      (branch H (initial F n x cap v) (native (R := R) F n x cap) (trace () _))
    ClassicalPort.residual out (outputOrder F n x (project cap live)) =
      CircuitPort.jointBranch F n x (nativeTable F n x H) out v := by
  dsimp only
  have padded : (relabel (Fin.castLEEmb (wireFit (nativeFit F n x) cap))).symm
        (branch H (initial F n x cap v) (native (R := R) F n x cap) (trace () _)) =
      embed cap (joint (F.run n x (nativeTable F n x H)) v) := by
    ext ⟨r,z⟩
    have lhs := native_slice F n x cap H v r
    have rhs := joint_slice (embedState (Fin.castLEEmb cap) (fun _ => false))
      (joint (F.run n x (nativeTable F n x H)) v) r
    rw [joint_slice] at rhs
    exact congrArg (fun u : Qubits W => u z) (lhs.trans rhs.symm)
  rw [padded, project_embed, outputOrder_residual]

end Activation

/-- One polynomial active width works for both native actors on all their
actual inputs. The bound depends only on the two circuit generators and
the two capped receive ports. -/
theorem exists_joint_width {O : LocalUC.Oracle} (Z A : LocalUC.Controller O) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n incoming,
        (CircuitPort.Description Z.circuit n (Z.read n incoming)).width ≤ B n ∧
        (CircuitPort.Description A.circuit n (A.read n incoming)).width ≤ B n := by
  obtain ⟨BZ,pZ,bZ⟩ := Z.exists_step_bound
  obtain ⟨BA,pA,bA⟩ := A.exists_step_bound
  refine ⟨fun n => BZ n + BA n, pZ.add pA, ?_⟩
  intro n incoming
  exact ⟨(Nat.le_add_right _ _).trans ((bZ n incoming).trans (Nat.le_add_right _ _)),
    (Nat.le_add_right _ _).trans ((bA n incoming).trans (Nat.le_add_left _ _))⟩

end EchoOT.NativeReplayWidth
