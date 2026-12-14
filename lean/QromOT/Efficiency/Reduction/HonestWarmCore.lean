import QromOT.Efficiency.Reduction.HonestWarmHash

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- A warmed adapter main request delegates to the fixed grouped reducer. -/
theorem honestAdapter_main (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : Writes P × Warm P) (r : PassiveExchange.Ready P)
    (e : (Empty ⊕ Reg) ⊕ FS.lend P .main ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestAdapterMachine encS keyS H base ch κ
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap e)
      ((M.handle (.inr (.inr .main))).run (.ready r,.inr st,(base.main,base.bind),ch))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (mainFun P (fun a => (st.1.main a).getD (base.main a))))
      pure ((Sum.inr none : ReceiverExchange.OuterRep P),PassiveExchange.Cache.ready r,
        (Sum.inr st : State H),(base.main,base.bind),ch)) d := by
  intro M
  unfold M honestAdapterMachine
  rw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr]
  simp [frozen, PassiveExchange.adapter, StateT.run, PassiveExchange.cachedNet, PassiveExchange.net,
    ReceiverExchange.wireCall, ProbOracleComp.simulate_query, liftImports_inr,
    Machine.runFrom_query,
    ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, simulate_wireMap_wireMap]
  erw [fixedGrouped_main, gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- A warmed adapter bind request delegates to the fixed grouped reducer. -/
theorem honestAdapter_bind (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : Writes P × Warm P) (r : PassiveExchange.Ready P)
    (e : (Empty ⊕ Reg) ⊕ FS.lend P .bind ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestAdapterMachine encS keyS H base ch κ
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap e)
      ((M.handle (.inr (.inr .bind))).run (.ready r,.inr st,(base.main,base.bind),ch))) d =
    ProbOracleComp.runWith (closedHandler W) (do
      let _ ← gateCall (Function.Embedding.inr.trans e)
        (xorGate (bindFun P base.bind))
      pure ((Sum.inr none : ReceiverExchange.OuterRep P),PassiveExchange.Cache.ready r,
        (Sum.inr st : State H),(base.main,base.bind),ch)) d := by
  intro M
  unfold M honestAdapterMachine
  rw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr]
  simp [frozen, PassiveExchange.adapter, StateT.run, PassiveExchange.cachedNet, PassiveExchange.net,
    ReceiverExchange.wireCall, ProbOracleComp.simulate_query, liftImports_inr,
    Machine.runFrom_query,
    ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, simulate_wireMap_wireMap]
  erw [fixedGrouped_bind, gateCall, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closedHandler_unitary, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
