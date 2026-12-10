module

public import EchoOT.NativeImplementationPrep
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
import Mathlib.Data.List.GetD

/-!
# Native reversible implementation of classical word routines

The pin's uniform Boolean compiler takes a polynomial-time word routine and
fixed input and output lengths. The gate list is then translated to the same
NOT, CNOT and Toffoli codes used by the native quantum controllers. Outputs
are identified by their wire numbers.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

structure ClassicalBlock {X : Type} (enc : X ↪ List Bool) (inputs outputs : X → ℕ)
    (f : X × List Bool → List Bool) where
  width : X → ℕ
  gates : X → List GateCode
  wires : X → List ℕ
  widthTime : ComputableInPolyTime width enc encUnary
  gatesTime : ComputableInPolyTime gates enc (encList encGateCode)
  wiresTime : ComputableInPolyTime wires enc (encList encNat)
  inputFits : ∀ a, inputs a ≤ width a
  outputLength : ∀ a, (wires a).length = outputs a
  outputFits : ∀ a j, j ∈ wires a → j < width a
  classical : ∀ a, GateCode.IsClassical (width a) (gates a)
  correct : ∀ a (x : Fin (inputs a) → Bool) (j : Fin (outputs a)),
    readBit (GateCode.classicalRun (gates a) (inputState (width a) (List.ofFn x)))
      ((wires a).getD j.val 0) =
        (f (a, List.ofFn x)).getD j.val false

/-- Any native polynomial-time deterministic word routine has a native
reversible gate implementation. The proof actually compiles every source
program and charges the generation of all wires and gates. -/
theorem classicalBlock_exists {X : Type} {enc : X ↪ List Bool}
    {inputs outputs : X → ℕ} {f : X × List Bool → List Bool}
    (inputTime : ComputableInPolyTime inputs enc encUnary)
    (outputTime : ComputableInPolyTime outputs enc encUnary)
    (time : ComputableInPolyTime f (encPair enc encBits) encBits) :
    Nonempty (ClassicalBlock enc inputs outputs f) := by
  obtain ⟨B, codeTime, eval⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily inputTime outputTime time
  let zero (a : X) := inputs a + (B a).code.1.length
  have listLen := (ComputableInPolyTime.length_list Cslib.Circuits.Boolean.encGate).comp codeTime.fst'
  have zeroTime := ComputableInPolyTime.unary_add' inputTime listLen
  let G (a : X) := Reversible.codes (inputs a) (zero a) (B a).code.1
  have GTime := Reversible.computableInPolyTime_codes inputTime zeroTime codeTime.fst'
  refine ⟨{
    width := fun a => zero a + 1
    gates := G
    wires := fun a => (B a).code.2
    widthTime := ComputableInPolyTime.unary_add' zeroTime (ComputableInPolyTime.const 1)
    gatesTime := GTime
    wiresTime := codeTime.snd'
    inputFits := fun a => by dsimp [zero]; omega
    outputLength := fun a => List.length_ofFn
    outputFits := fun a j hj => ?_
    classical := fun a => Reversible.isClassical_codes le_rfl (Nat.lt_succ_self _)
    correct := fun a x j => ?_ }⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    have hi := ((B a).outputs i).toNat_lt
    change ((B a).outputs i).toNat < zero a + 1
    dsimp only [zero]
    rw [Cslib.Circuits.Circuit.length_code_fst]
    exact hi.trans (Nat.lt_succ_self _)
  · have hx : (List.ofFn x).length ≤ zero a + 1 := by
      dsimp [zero]
      rw [List.length_ofFn]
      omega
    have computes := Reversible.readBit_classicalRun_codes (show inputs a + (B a).code.1.length ≤ zero a from le_rfl)
      (Nat.lt_succ_self _) (List.length_ofFn) (readBit_inputState hx) (((B a).outputs j).toNat)
    change readBit (GateCode.classicalRun (G a) (inputState (zero a + 1) (List.ofFn x)))
      (((B a).code.2).getD j.val 0) = _
    rw [Cslib.Circuits.Circuit.code, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
      computes, ← Cslib.Circuits.Circuit.eval_eq_getD]
    exact eval a x j

end EchoOT.NativeImplementation
