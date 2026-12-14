import QromOT.Efficiency.Reduction.HonestPrepare

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The native schedule of a prepared passive adapter is its corresponding
classical schedule. Rest-phase deliveries execute through the actual private
reducer and retain its new state even if decoding yields no message. -/
theorem hosted_scheduleHonest (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (r : PassiveReads.Small P) (q : ReceiverRuntime.Schedule P) :
    let K := (fixedGroupedCore encS keyS H base ch κ).host
      (Empty ⊕ FS.lend P (ReceiverPublicCaller.toClassical q).native)
    let lift := liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    K.runFrom (ProbOracleComp.simulate lift
      (PassiveExchange.net (ReceiverPublicCaller.toClassical q).native
        (PassiveReads.attach (honestTab base) r))) (st,(base.main,base.bind),ch) =
    (fun ((m,v),s') => ((Sum.inr m,PassiveReads.attach (honestTab base) v),s',(base.main,base.bind),ch)) <$>
      ProbOracleComp.sample ((scheduleHonest H base ch q r).run st) := by
  intro K lift
  cases q with
  | read i => rfl
  | inject i m => rfl
  | deliver i =>
    change K.runFrom (ProbOracleComp.simulate lift
      (PassiveExchange.deliveryWith PassiveExchange.deliverCall i (PassiveReads.attach (honestTab base) r)))
        (st,(base.main,base.bind),ch) = _
    rw [← PassiveReads.delivery_map (honestTab base) i r,
      ProbOracleComp.simulate_map, Machine.runFrom_map]
    obtain ⟨hashes,p,stage,fromSender,fromReceiver⟩ := r
    cases p with
    | none => rfl
    | some p =>
      cases stage with
      | keys => rcases fin_two_cases i with rfl|rfl <;> rfl
      | response => rcases fin_two_cases i with rfl|rfl <;> rfl
      | rest =>
        unfold scheduleHonest PassiveExchange.deliveryWith
        rw [ProbOracleComp.simulate_bind, Machine.runFrom_bind]
        erw [hosted_innerDeliver H encS keyS base ch κ i st]
        simp only [ProbOracleComp.simulate_pure, Machine.runFrom_pure, bind_pure_comp,
          Functor.map_map, StateT.run_map,
          ProbOracleComp.sample_map]
        rfl

end QromOT.BatchOT.Global.CertifiedFixed
