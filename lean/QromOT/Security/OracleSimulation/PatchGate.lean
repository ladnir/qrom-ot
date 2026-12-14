module

public import QromOT.Security.OracleSimulation.PatchProtocol
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit

/-!
# Sequential routed queries on the native quantum device

Two XOR gates on the same lent wires compose in reverse chronological matrix order. The
equality keeps the entire mixed post-state, including an arbitrary finite reference system.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] {k : ℕ}

abbrev gateCall (e : Fin k ↪ W) (U : Gate k) : ProbOracleComp (ClosedPorts W) Unit :=
  ProbOracleComp.query (spec := ClosedPorts W) (.inl ⟨k, e, .unitary U⟩)

/-- Apply two unitaries sequentially to the same placed wires, then return the same value. -/
theorem run_gate_pair (e : Fin k ↪ W) (U V : Gate k) (x : α)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall e U
      let _ ← gateCall e V
      pure x) d =
    ProbOracleComp.runWith (closedHandler W) (do let _ ← gateCall e (V * U); pure x) d := by
  simp only [gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure,
    map_mul, DeviceState.evolve_mul]

/-- Three sequential gates, retaining the same joint state and return value. -/
theorem run_gate_triple (e : Fin k ↪ W) (U V Y : Gate k) (x : α)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall e U
      let _ ← gateCall e V
      let _ ← gateCall e Y
      pure x) d =
    ProbOracleComp.runWith (closedHandler W) (do let _ ← gateCall e (Y * V * U); pure x) d := by
  simp only [gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure,
    map_mul, DeviceState.evolve_mul]

variable {P : Params} [Nonempty P.Table]

/-- The patched table machines' main query, on its actual wires in an arbitrary enclosing
register, has the exact final state of the single eager-table gate. -/
theorem patched_main_run (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) (T : P.Table) (Hb : P.BindTable)
    (e : (Empty ⊕ Empty ⊕ Empty) ⊕ Fin (bits P.Addr + P.w) ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap e) (((patchedTables wm wb).handle .mainQuery).run ((), T, Hb))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (mainFun P (fun x => (wm x).getD (T x))))
      pure ((), ((), T, Hb))) d := by
  let q := (Function.Embedding.inr.trans e)
  change ProbOracleComp.runWith _ (do
    let _ ← gateCall q (xorGate (typedTableAnswer (mainEnc P)
      (routedAddr (decode P.Addr) (fun x => (wm x).isSome)) T))
    let _ ← gateCall q (xorGate (writeAnswer (mainEnc P) (decode P.Addr) wm))
    pure ((), ((), T, Hb))) d = _
  rw [run_gate_pair, write_gate, ← routedAddr_false (decode P.Addr), main_gate_eq]

/-- The patched table machines' binding query, on its actual wires in an arbitrary enclosing
register, has the exact final state of the single eager-table gate. -/
theorem patched_bind_run (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) (T : P.Table) (Hb : P.BindTable)
    (e : (Empty ⊕ Empty ⊕ Empty) ⊕ Fin (bits P.Packet + P.wb) ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap e) (((patchedTables wm wb).handle .bindQuery).run ((), T, Hb))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (bindFun P (fun p => (wb p).getD (Hb p))))
      pure ((), ((), T, Hb))) d := by
  let q := (Function.Embedding.inr.trans e)
  change ProbOracleComp.runWith _ (do
    let _ ← gateCall q (xorGate (typedTableAnswer (bindEnc P)
      (routedAddr (decode P.Packet) (fun p => (wb p).isSome)) Hb))
    let _ ← gateCall q (xorGate (writeAnswer (bindEnc P) (decode P.Packet) wb))
    pure ((), ((), T, Hb))) d = _
  rw [run_gate_pair, write_gate, ← routedAddr_false (decode P.Packet), bind_gate_eq]

end QromOT.BatchOTq.Compact
