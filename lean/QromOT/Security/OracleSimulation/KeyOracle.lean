module

public import QromOT.Security.OracleSimulation.PatchGate
public import QromOT.Security.OracleSimulation.KeyRefresh

/-!
# Independent base, refresh, and binding oracles for the active reduction

Each main query is routed using two address predicates. Base and refresh queries can reuse the
same lent wires. Local writes are applied only outside the refreshed slice. A classical read
uses at most one backend. Exposing the three raw backends lets the controller change the
predicate between activations while retaining all three backend states.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable (P : Params)

abbrev TripleLend := Sum.elim (Port.Lend (X := P.Addr) (bits P.Addr) P.w) (RoutedLend P)
abbrev TripleReply := Port.Reply P.Val ⊕ₒ RoutedReply P

variable {P}

noncomputable def refreshProtocol (slice : P.Addr → Bool)
    (wr : (x : P.Addr) → Option (P.Val x)) :
    QMachine Empty (TripleLend P) (TripleReply P) (RO.lend P) (RO.reply P) where
  State := Unit
  init := pure ()
  handle
    | .mainQuery => StateT.lift do
      let _ ← ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
        (.inr ⟨.inl (.query (fun x => slice x || (wr x).isSome)), Function.Embedding.inr⟩)
      let _ ← ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
        (.inr ⟨.inr (.inl (.query (fun x => !slice x))), Function.Embedding.inr⟩)
      ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (writeAnswer (mainEnc P)
          (decode P.Addr) (fun x => if slice x then none else wr x)))⟩)
    | .bindQuery => StateT.lift (ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
        (.inr ⟨.inr (.inr (.query fun _ => false)), Function.Embedding.inr⟩))
    | .mainRead x => if slice x then
        StateT.lift (ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
          (.inr ⟨.inr (.inl (.read x)), Function.Embedding.inr⟩))
      else match wr x with
        | some v => pure v
        | none => StateT.lift (ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
            (.inr ⟨.inl (.read x), Function.Embedding.inr⟩))
    | .bindRead p => StateT.lift (ProbOracleComp.query (spec := QPorts _ (TripleLend P) (TripleReply P))
        (.inr ⟨.inr (.inr (.read p)), Function.Embedding.inr⟩))

variable [Nonempty P.Table]

noncomputable abbrev tripleTables (P : Params) [Nonempty P.Table] :=
  Parallel.pair (tableMain P) (Parallel.pair (tableMain P) (tableBind P))

noncomputable abbrev tripleCompressed (P : Params) [Nonempty P.Table] :=
  Parallel.pair (compressedMain P) (Parallel.pair (compressedMain P) (compressedBind P))

/-- One caller may adapt its routes over time and reuse lent wires across all three machines. -/
theorem triple_run : RunEq (tripleCompressed P) (tripleTables P) :=
  Parallel.congr (main_runEq P) (Parallel.congr (main_runEq P) (bind_runEq P))

abbrev tripleReg := Empty ⊕ Empty ⊕ Empty ⊕ Empty

theorem refresh_answers (slice : P.Addr → Bool) (wr : (x : P.Addr) → Option (P.Val x))
    (O : Type) {L V : Type} (e : (O ⊕ tripleReg) ⊕ L ↪ V)
    (T v : P.Table) (Hb : P.BindTable) :
    AnswersReads (((refreshProtocol slice wr).comp (tripleTables P)).below O e)
      (fun x => if slice x then v x else (wr x).getD (T x)) Hb ((), T, v, Hb) := by
  constructor
  · intro x i
    erw [QMachine.below_handle_inr, QMachine.comp_handle_run_below]
    cases h : slice x <;> cases hw : wr x <;> simp only [refreshProtocol, h, hw] <;> rfl
  · intro x i
    rfl

theorem refreshed_main_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (slice : P.Addr → Bool) (wr : (x : P.Addr) → Option (P.Val x)) (T v : P.Table) (Hb : P.BindTable)
    (e : tripleReg ⊕ Fin (bits P.Addr + P.w) ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap e)
      ((((refreshProtocol slice wr).comp (tripleTables P)).handle .mainQuery).run ((), T, v, Hb))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (mainFun P (fun x => if slice x then v x else (wr x).getD (T x))))
      pure ((), ((), T, v, Hb))) d := by
  let q := Function.Embedding.inr.trans e
  change ProbOracleComp.runWith _ (do
    let _ ← gateCall q (xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
      (fun x => slice x || (wr x).isSome)) T))
    let _ ← gateCall q (xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
      (fun x => !slice x)) v))
    let _ ← gateCall q (xorGate (writeAnswer (mainEnc P) (decode P.Addr)
      (fun x => if slice x then none else wr x)))
    pure ((), ((), T, v, Hb))) d = _
  rw [run_gate_triple, route_refresh_write, ← routedAddr_false (decode P.Addr), main_gate_eq]

end QromOT.BatchOTq.Compact
