import QromOT.Efficiency.Reduction.HonestAdapter

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The actual grouped passive party activation is classical. A party request
warms the six-round reducer without preparing the outer four-round cache. -/
theorem fixedGrouped_party (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (i : Fin 2) (y : BatchInput P) (st : State H) :
    ((fixedGroupedCore encS keyS H base ch κ).handle (.inl (i,y))).run
      (st,(base.main,base.bind),ch) =
      let (w,v) := readyValue H base.main base.bind ch st
      let (a,v') := QromOT.BatchOTq.Passive.inputP i y
        (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
      pure (a,.inr (w,Warm.erase v'),(base.main,base.bind),ch) := by
  change ((grouped encS keyS H (pure ch) κ).handle (.inl (i,y))).run _ = _
  rw [handle_grouped]
  simp only [step, Machine.runFrom_pure, map_pure]

/-- A direct party input leaves the adapter's prefix cache untouched. -/
theorem honestAdapter_party (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (i : Fin 2) (y : BatchInput P) (st : State H) (front : PassiveExchange.Cache P) :
    ((honestAdapterMachine encS keyS H base ch κ).handle (.inl (i,y))).run
      (front,st,(base.main,base.bind),ch) =
      let (w,v) := readyValue H base.main base.bind ch st
      let (a,v') := QromOT.BatchOTq.Passive.inputP i y
        (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
      pure (a,front,.inr (w,Warm.erase v'),(base.main,base.bind),ch) := by
  unfold honestAdapterMachine
  rw [QMachine.comp_handle_run_below]
  erw [QMachine.liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query, QMachine.below_handle_inr,
    fixedGrouped_party, ProbOracleComp.simulate_pure, map_pure]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
