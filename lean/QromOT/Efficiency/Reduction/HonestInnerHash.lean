import QromOT.Efficiency.Reduction.HonestCore

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

set_option maxRecDepth 1000 in
/-- The checked passive reducer's main hash call applies the actual sparse
write over the selected table and retains both the table and challenge. -/
theorem fixedGrouped_main (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H)
    (e : Reg ⊕ RLend P (.inr (.inr (.ro .mainQuery))) ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let r := readyValue H base.main base.bind ch st
    ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap e) (((fixedGroupedCore encS keyS H base ch κ).handle
        (.inr (.inr (.ro .mainQuery)))).run (st,(base.main,base.bind),ch))) d =
      ProbOracleComp.runWith (closedHandler W) (do
        let _ ← gateCall (Function.Embedding.inr.trans e)
          (xorGate (mainFun P (fun a => (r.1.main a).getD (base.main a))))
        pure (Sum.inr none, .inr r, (base.main,base.bind),ch)) d := by
  intro r
  change ProbOracleComp.runWith _ (ProbOracleComp.simulate _ (((grouped encS keyS H (pure ch) κ).handle _).run _)) d = _
  rw [handle_grouped, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map]
  let u := xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
    (fun x => (r.1.main x).isSome)) base.main)
  let v := xorGate (writeAnswer (mainEnc P) (decode P.Addr) r.1.main)
  change PMF.map _ (ProbOracleComp.runWith _ (do
    let _ ← gateCall (Function.Embedding.inr.trans e) u
    let _ ← gateCall (Function.Embedding.inr.trans e) v
    pure ((Sum.inr none, r.2), (base.main,base.bind),ch)) d) = _
  rw [run_gate_pair]
  unfold u v
  rw [write_gate, ← routedAddr_false (decode P.Addr), main_gate_eq]
  simp only [gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

set_option maxRecDepth 1000 in
/-- The same checked passive reducer reads the fixed packet hash without
altering it. The warm state update is retained even on the first call. -/
theorem fixedGrouped_bind (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H)
    (e : Reg ⊕ RLend P (.inr (.inr (.ro .bindQuery))) ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let r := readyValue H base.main base.bind ch st
    ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap e) (((fixedGroupedCore encS keyS H base ch κ).handle
        (.inr (.inr (.ro .bindQuery)))).run (st,(base.main,base.bind),ch))) d =
      ProbOracleComp.runWith (closedHandler W) (do
        let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (bindFun P base.bind))
        pure (Sum.inr none, .inr r, (base.main,base.bind),ch)) d := by
  intro r
  change ProbOracleComp.runWith _ (ProbOracleComp.simulate _ (((grouped encS keyS H (pure ch) κ).handle _).run _)) d = _
  rw [handle_grouped, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map]
  let u := xorGate (typedTableAnswer (bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) base.bind)
  let v := xorGate (writeAnswer (bindEnc P) (decode P.Packet) (fun _ => none))
  change PMF.map _ (ProbOracleComp.runWith _ (do
    let _ ← gateCall (Function.Embedding.inr.trans e) u
    let _ ← gateCall (Function.Embedding.inr.trans e) v
    pure ((Sum.inr none, r.2), (base.main,base.bind),ch)) d) = _
  rw [run_gate_pair]
  unfold u v
  have hh := write_gate (bindEnc P) (decode P.Packet) (fun _ => none) base.bind
  erw [hh, ← routedAddr_false (decode P.Packet), bind_gate_eq]
  simp only [gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
