import EchoOT.BatchOT.Global.PassiveLocalBase

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open EchoOT.BatchOTq.Passive Receiver.Rows SimP
open PassiveRuntime (Phase Active)
open ReceiverRuntime (Schedule)
variable {P : Params}

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]


set_option maxHeartbeats 1200000 in
theorem correction (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (T : Tables P) (v : Compact.PassiveView P) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr (query (.deliver 1))))).run
      (represent T v (some .correction) f)) =
      (fun (r,a,f') => (Sum.inr r,represent T a.v (some a.phase) f')) <$>
        ProbOracleComp.sample (PassiveFlat.classical (.deliver 1) ⟨v,.correction⟩ f) := by
  rw [raw_inner,QMachine.comp_handle_run_below]
  erw [QMachine.liftRight_handle_inr]
  simp only [query, represent,cache,FS.PassiveExchange.adapter,FS.PassiveExchange.cachedNet,StateT.run,
    FS.PassiveExchange.net,FS.PassiveExchange.deliveryWith,FS.PassiveExchange.deliverCall,ReceiverExchange.wireCall,
    pure_bind,bind_assoc, ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,ProbOracleComp.simulate_pure,
    liftImports,Machine.runFrom_bind,Machine.runFrom_query,Machine.runFrom_pure]
  have low : ((inner encS H κ).handle (.inr (.inr (.deliver 1))))
      (simState T v (some .correction),f) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet (.deliver 1) (simState T v (some .correction)) f) := rfl
  erw [low]
  cases ready : f.receiverChoice <;>
    simp only [idealNet,idealRecv,simState,PassiveFlat.classical,BatchState.status,ready,Option.isSome_some,
      Option.isSome_none, Bool.not_true,Bool.not_false, Bool.false_eq_true,ite_true,ite_false,
      recvF5,bind_pure_comp,ProbOracleComp.sample_map,ProbOracleComp.sample_pure,ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample,map_pure,Functor.map_map] <;>
    rfl

set_option maxHeartbeats 1200000 in
theorem payload (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (T : Tables P) (v : Compact.PassiveView P) (f : BatchState P) (u : P.Choice) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr (query (.deliver 0))))).run
      (represent T v (some (.payload u)) f)) =
      (fun (r,a,f') => (Sum.inr r,represent T a.v (some a.phase) f')) <$>
        ProbOracleComp.sample (PassiveFlat.classical (.deliver 0) ⟨v,(.payload u)⟩ f) := by
  rw [raw_inner,QMachine.comp_handle_run_below]
  erw [QMachine.liftRight_handle_inr]
  simp only [query, represent,cache,FS.PassiveExchange.adapter,FS.PassiveExchange.cachedNet,StateT.run,
    FS.PassiveExchange.net,FS.PassiveExchange.deliveryWith,FS.PassiveExchange.deliverCall,ReceiverExchange.wireCall,
    pure_bind,bind_assoc, ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,ProbOracleComp.simulate_pure,
    liftImports,Machine.runFrom_bind,Machine.runFrom_query,Machine.runFrom_pure]
  have low : ((inner encS H κ).handle (.inr (.inr (.deliver 0))))
      (simState T v (some (.payload u)),f) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet (.deliver 0) (simState T v (some (.payload u))) f) := rfl
  erw [low]
  cases ready : f.senderMsgs <;>
    simp only [idealNet,idealSend,simState,PassiveFlat.classical,BatchState.status,ready,Option.isSome_some,
      Option.isSome_none, Bool.not_true,Bool.not_false, Bool.false_eq_true,ite_true,ite_false,
      sendF6,bind_pure_comp,ProbOracleComp.sample_map,ProbOracleComp.sample_pure,ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample,ProbOracleComp.simulate_pure,map_pure,Functor.map_map] <;>
    rfl
end EchoOT.BatchOT.Global.PassiveLocal
