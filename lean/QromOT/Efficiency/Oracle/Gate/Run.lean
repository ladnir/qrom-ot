import QromOT.Efficiency.Oracle.Gate.Basic
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.CleanXor.Uniform
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-! # Exact evolution of a gate list inside a larger register -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum Matrix
variable {V W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] {n : ℕ}

private theorem issueCodes_cons_gate (v : Fin n ↪ V) (c : PhaseGateCode) (cs : List PhaseGateCode)
    (g : PlacedGate n) (h : PhaseGateCode.toPlacedGate? n c = some g) :
    issueCodes (L := fun _ : Empty => Empty) (I := OracleSpec.empty) v (c :: cs) =
      ProbOracleComp.query (spec := ClosedPorts V)
          (.inl ⟨g.arity, g.wires.trans v, .unitary g.gate⟩)
        >>= fun _ => issueCodes v cs := by
  rw [issueCodes, h]
  rfl

/-- Running the issued elementary gates beside any additional wires is the exact
evolution under the placed circuit matrix. The mixed state includes the reference. -/
theorem run_issueCodes (v : Fin n ↪ V) (e : V ↪ W) (cs : List PhaseGateCode)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
        (ProbOracleComp.simulate (wireMap e) (issueCodes v cs)) d =
      pure ((), d.evolve (place (v.trans
        (e.trans (Wires.equiv (W := W)).toEmbedding))
        (Circuit.ofPhaseCodes n cs).matrix)) := by
  induction cs generalizing d with
  | nil =>
    simp [issueCodes, Circuit.ofPhaseCodes, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  | cons c cs ih =>
    cases hg : PhaseGateCode.toPlacedGate? n c with
    | none => simpa [issueCodes, Circuit.ofPhaseCodes_cons, Circuit.ofPhaseCodes, hg] using ih d
    | some g =>
      rw [issueCodes_cons_gate v c cs g hg]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, wireMap_inl, QOp.map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary,
        PMF.pure_bind]
      rw [ih, Circuit.ofPhaseCodes_cons]
      have hc : Circuit.ofPhaseCodes n [c] = [g] := by
        simp [Circuit.ofPhaseCodes, hg]
      rw [hc, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, map_mul,
        DeviceState.evolve_mul]
      change pure ((), (d.evolve (place (g.wires.trans
        (v.trans (e.trans (Wires.equiv (W := W)).toEmbedding))) g.gate)).evolve _) = _
      rw [PlacedGate.matrix, place_place]


def phase (gs : List GateCode) : List PhaseGateCode := gs.map (fun g => ⟨false,g⟩)

theorem run_clean {a b : ℕ} {f : (Fin a → Bool) → Fin b → Bool}
    {gs : List GateCode} (h : CleanXor.Implements n gs f) (v : Fin (a + n + b) ↪ V)
    (e : V ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
        (ProbOracleComp.simulate (wireMap e) (issueCodes v (phase gs))) d =
      pure ((), d.evolve (place (v.trans (e.trans (Wires.equiv (W := W)).toEmbedding))
        (Circuit.ofCodes (a + n + b) gs).matrix)) ∧
    ∀ x y, (Circuit.ofCodes (a + n + b) gs).eval (ket (CleanXor.frame n x y)) =
      ket (CleanXor.frame n x (fun j => y j ^^ f x j)) := by
  constructor
  · rw [run_issueCodes, phase, Circuit.ofPhaseCodes_map]
  · intro x y
    rw [Circuit.eval_ofCodes_ket h.1, h.2]

end QromOT.BatchOT.Global.CertifiedGate
