module

public import EchoOT.NativeImplementationBatchInput
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic

/-!
# Additional native wires for an oracle circuit

An existing native program acts on the same prefix in a wider register.
Its query and response wires keep their original placement. Additional
private wires can hold retained controller memory or classical garbage.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum

private theorem nativeQuery_extend {w W a b : ℕ} (h : w ≤ W) (fit : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin W → Bool) (ψ : Qubits w) :
    Circuit.eval (OracleCircuit.toCircuit W H [.query]) (embedState (blockEmb 0 (by omega)) x ψ) =
      embedState (blockEmb 0 (by omega)) x ((OracleCircuit.toCircuit w H [.query]).eval ψ) := by
  let E := blockEmb 0 (show 0 + w ≤ W by omega)
  have largeFit : a + b ≤ W := fit.trans h
  have small : OracleCircuit.toCircuit w H [.query] = [xorQuery H (Fin.castLEEmb fit)] := by
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, fit]
  have large : OracleCircuit.toCircuit W H [.query] = [xorQuery H (Fin.castLEEmb largeFit)] := by
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, largeFit]
  have wire : (Fin.castLEEmb fit).trans E = Fin.castLEEmb largeFit :=
    Function.Embedding.ext fun i => Fin.ext (by simp [E, blockEmb_apply_val])
  have mapped : Circuit.mapWires E [xorQuery H (Fin.castLEEmb fit)] =
      [xorQuery H (Fin.castLEEmb largeFit)] := by
    simp only [Circuit.mapWires_cons, Circuit.mapWires_nil]
    change [xorQuery H ((Fin.castLEEmb fit).trans E)] = _
    rw [wire]
  rw [small, large, ← mapped]
  exact Circuit.eval_mapWires_embedState _ _ _ _

/-- Attaching private wires preserves the source circuit's full quantum map
and query placement. The new wires may carry any fixed surrounding string. -/
theorem nativeProgram_extend {w W a b : ℕ} (h : w ≤ W)
    (H : (Fin a → Bool) → Fin b → Bool) (gs : OracleCircuit)
    (wf : ∀ gate ∈ gs, gate.WellFormed a b w) (x : Fin W → Bool) (ψ : Qubits w) :
    let E := blockEmb 0 (show 0 + w ≤ W by omega)
    Circuit.eval (OracleCircuit.toCircuit W H gs) (embedState E x ψ) =
      embedState E x ((OracleCircuit.toCircuit w H gs).eval ψ) := by
  induction gs generalizing ψ with
  | nil => simp [OracleCircuit.toCircuit, Circuit.eval_nil]
  | cons g gs ih =>
    let E := blockEmb 0 (show 0 + w ≤ W by omega)
    have this := wf g (List.mem_cons_self ..)
    have head : Circuit.eval (OracleCircuit.toCircuit W H [g]) (embedState E x ψ) =
        embedState E x ((OracleCircuit.toCircuit w H [g]).eval ψ) := by
      cases g with
      | query => exact nativeQuery_extend h this H x ψ
      | gate g =>
        have unchanged : shiftPhase 0 g = g := by
          rcases g with ⟨flag,b,t,cs⟩
          simp [shiftPhase, GateCode.shift]
        have small : OracleCircuit.toCircuit w H [.gate g] = Circuit.ofPhaseCodes w [g] :=
          OracleCircuit.toCircuit_map_gate H [g]
        have large : OracleCircuit.toCircuit W H [.gate g] = Circuit.ofPhaseCodes W [g] :=
          OracleCircuit.toCircuit_map_gate H [g]
        rw [small, large, ← unchanged]
        simpa only [unchanged] using shiftPhase_embed (offset := 0) (by omega) g this x ψ
    dsimp only
    change Circuit.eval (OracleCircuit.toCircuit W H ([g] ++ gs)) (embedState E x ψ) =
      embedState E x ((OracleCircuit.toCircuit w H ([g] ++ gs)).eval ψ)
    simp only [OracleCircuit.toCircuit_append, Circuit.eval_append, head]
    exact ih (fun gate mem => wf gate (List.mem_cons_of_mem _ mem)) _

end EchoOT.NativeImplementation
