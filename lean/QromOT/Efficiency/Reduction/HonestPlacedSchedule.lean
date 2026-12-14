import QromOT.Efficiency.Reduction.HonestSchedule
import QromOT.Efficiency.Reduction.HonestHost

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem honestPlaced_schedule_warm (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (r : PassiveReads.Small P) (q : ReceiverRuntime.Schedule P)
    (e : FS.lend P (ReceiverPublicCaller.toClassical q).native ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    M.closedCall W Ref (.inr ⟨.inr (.inr (ReceiverPublicCaller.toClassical q).native),e⟩)
      ((.ready (PassiveReads.attach (honestTab base) r),st,(base.main,base.bind),ch),d) =
    ((scheduleHonest H base ch q r).run st).eval.map fun ((m,v),s') =>
      (Sum.inr m,(PassiveExchange.Cache.ready (PassiveReads.attach (honestTab base) v),
        s',(base.main,base.bind),ch),d) := by
  intro M
  let n := (ReceiverPublicCaller.toClassical q).native
  let v := PassiveReads.attach (honestTab base) r
  have hh : PassiveExchange.cachedNet n (.ready v) =
      Prod.map id PassiveExchange.Cache.ready <$> PassiveExchange.net n v := by
    simp [PassiveExchange.cachedNet, ← bind_pure_comp]
    rfl
  unfold M
  rw [honestPlaced_call]
  unfold honestAdapterMachine
  rw [QMachine.comp_handle_run, QMachine.liftRight_handle_inr, QMachine.host_runFrom_wireMap,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, simulate_wireMap_wireMap,
    simulate_wireMap_wireMap]
  simp only [frozen, PassiveExchange.adapter, StateT.run]
  erw [hh, ProbOracleComp.simulate_map, Machine.runFrom_map,
    hosted_scheduleHonest encS keyS H base ch κ st r q]
  simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample, Functor.map_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp]
  rfl

theorem honestPlaced_schedule (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (s : HonestPublicState H)
    (q : ReceiverRuntime.Schedule P) (e : FS.lend P (ReceiverPublicCaller.toClassical q).native ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    M.closedCall W Ref (.inr ⟨.inr (.inr (ReceiverPublicCaller.toClassical q).native),e⟩)
      ((PassiveReads.stateMap (s.2,honestTab base),s.1,(base.main,base.bind),ch),d) =
    (honestLocalStep H base ch (.inr (.inr q)) s).map fun (m,(s',c)) =>
      (m,(PassiveReads.stateMap (c,honestTab base),s',(base.main,base.bind),ch),d) := by
  intro M
  unfold M
  refine (honestPlaced_split encS keyS H base ch κ (ReceiverPublicCaller.toClassical q).native
    e s.1 s.2 d).trans ?_
  obtain ⟨st,front⟩ := s
  simp only [honestLocalStep, honestPreparation, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support _ _ _
  intro r hr
  obtain ⟨v,s'⟩ := r
  exact honestPlaced_schedule_warm encS keyS H base ch κ s' v q e d

end QromOT.BatchOT.Global.CertifiedFixed
