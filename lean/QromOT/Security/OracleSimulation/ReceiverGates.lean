module

public import QromOT.Security.OracleSimulation.ReceiverCore
public import QromOT.Security.OracleSimulation.PatchGate

/-! # Coherent activations of the receiver simulator with both routed table machines -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Place device operations in the enclosing register and give ideal calls their handler. -/
def closeIdeal {V : Type} (e : V ↪ W) (h : (g : FQ P) → ProbOracleComp (ClosedPorts W) (FRep P)) :
    (q : _) → ProbOracleComp (ClosedPorts W) (QPorts V (FLend P) (FSpec P) q)
  | .inl op => ProbOracleComp.query (spec := ClosedPorts W) (.inl (op.map e))
  | .inr ⟨g,_⟩ => h g

/-- A coherent main-oracle query is the audited XOR on the lent wires. -/
theorem tables_main_run (encS : ProbComp P.EncCoins) (s : Memory P) (T : P.Table)
    (Hb : P.BindTable) (e : (Empty ⊕ Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery) ↪ W)
    (h : (g : FQ P) → ProbOracleComp (ClosedPorts W) (FRep P))
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (closeIdeal e h)
      (((simRt encS).handle (.inr (.ro .mainQuery))).run (s,T,Hb))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (mainFun P T))
      pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s,T,Hb)) d := by
  change ProbOracleComp.runWith _ (do
    let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (typedTableAnswer (mainEnc P)
      (routedAddr (decode P.Addr) (fun _ => false)) T))
    pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s,T,Hb)) d = _
  rw [main_gate_eq]

/-- The programmed binding query of the actual table-backed machine agrees with the single
audited XOR, including its entire joint quantum state on an arbitrary reference. -/
theorem tables_bind_run (encS : ProbComp P.EncCoins) (s : Memory P) (T : P.Table)
    (Hb : P.BindTable) (e : (Empty ⊕ Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery) ↪ W)
    (h : (g : FQ P) → ProbOracleComp (ClosedPorts W) (FRep P))
    (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (closeIdeal e h)
      (((simRt encS).handle (.inr (.ro .bindQuery))).run (s,T,Hb))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (bindFun P (s.programmed.elim Hb (fun p => Function.update Hb p s.h))))
      pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s,T,Hb)) d := by
  obtain ⟨r,η,ξ,ζ,hb,oM,ph,out,rOut,pg⟩ := s
  cases pg with
  | none =>
    let s : Memory P := ⟨r,η,ξ,ζ,hb,oM,ph,out,rOut,none⟩
    change ProbOracleComp.runWith _ (do
      let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (typedTableAnswer (bindEnc P)
        (routedAddr (decode P.Packet) (fun _ => false)) Hb))
      pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s,T,Hb)) d = _
    rw [bind_gate_eq]
    rfl
  | some pkt =>
    let s : Memory P := ⟨r,η,ξ,ζ,hb,oM,ph,out,rOut,some pkt⟩
    let write := receiverBindWrite pkt hb
    change ProbOracleComp.runWith _ (do
      let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (typedTableAnswer (bindEnc P)
        (routedAddr (decode P.Packet) (fun x => (write x).isSome)) Hb))
      let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (writeAnswer (bindEnc P)
        (decode P.Packet) write))
      pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s,T,Hb)) d = _
    rw [run_gate_pair, receiverBindWrite_gate]
    rfl

end QromOT.BatchOTq.Compact.ReceiverCore
