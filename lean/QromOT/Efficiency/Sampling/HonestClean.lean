import QromOT.Efficiency.Sampling.HonestPlan

/-! # Bounded-workspace machine for the passive test

Preparation can run on the first global query or on a successful nonempty
write. Keep that classical draw before issuing the clean gate. The same
draw is used on both sides of the padding invariant.
-/
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedLayout AuthReceiverReplay SessionRouting
open AuthReceiverReplayCaller (LocalL LocalR)
open OracleComp (sumHandler)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

set_option backward.isDefEq.respectTransparency false
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] (H : RowHiding P)

open CertifiedGate RoutedOracle
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
set_option maxHeartbeats 1800000
variable [Nonempty P.Table]
variable [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The raw answer is built only after the real passive prefix is prepared.
The first accepted nonempty foreign write also prepares it, matching its
unmodified replay basis reads. Rejected and empty writes do not prepare it. -/
noncomputable def honestClean (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (b : ℕ) :
    QMachine (Fin b) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P)) where
  State := HonestDirectState H Sid
  init := (fun c => (.inl c, none, [])) <$> coins encS keyS H
  handle
    | .inl (.inl (i,y)) => fun (st,front,c) =>
      let (w,v) := readyValue H base.main base.bind ch st
      let (a,v') := QromOT.BatchOTq.Passive.inputP i y
        (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
      pure (a,.inr (w,Warm.erase v'),front,c)
    | .inl (.inr (.inl _)) => fun st => pure (.inl none,st)
    | .inl (.inr (.inr q)) => fun (st,front,c) => do
      let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
      let ((a,v'),st'') ← ProbOracleComp.sample ((scheduleHonest H base ch q v).run st')
      pure (.inr a,st'',some v',c)
    | .inr (_, .eval) => fun (st,front,c) => do
      let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
      let w := (readyValue H base.main base.bind ch st').1
      (D w v c).issue b
      pure ((),st',some v,c)
    | .inr (origin, .program ws) => fun (st,front,c) =>
      match origin with
      | .component ⟨i,none⟩ =>
        if i = sid then pure (false,st,front,c)
        else match ws with
        | [] => pure (true,st,front,c)
        | a :: as => do
          let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
          let raw := Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}
          pure (true,st',some v,deltaBatch raw i (a :: as) ++ c)
      | _ => pure (false,st,front,c)

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem honestClean_run (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (b limit : ℕ)
    (ok : ∀ w v (c : Cache P Sid), c.length ≤ limit →
      (D w v c).impl (honestWarmAnswer sid base foreign w v c) b)
    {α : Type} {Y : ProbOracleComp (QPorts W
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P))) α}
    (hY : OracleComp.IsCostBounded (portCost (direct (writeCost (P := P)))) Y limit)
    (ρ : Device W Ref) :
    (honestClean H sid encS keyS base foreign ch κ D b).run Y ρ =
      (honestDirectMachine H sid encS keyS base foreign ch κ).run Y ρ := by
  let M := honestDirectMachine H sid encS keyS base foreign ch κ
  let N := honestClean H sid encS keyS base foreign ch κ D b
  refine run_pad M N (fun x => x) (PMF.map_id _).symm _
    (fun x : HonestDirectState H Sid => x.2.2.length) limit ?_ ?_ ?_ hY ρ
  · intro x hx
    simp only [M,honestDirectMachine,ProbComp.eval_map,PMF.support_map] at hx
    rcases hx with ⟨y,_,rfl⟩
    rfl
  · rintro ((⟨i,y⟩ | _ | q) | ⟨origin,req⟩) e ⟨st,front,c⟩ t ht
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · erw [QMachine.closedCall_inr M,QMachine.closedCall_inr N]
      simp only [M,N,honestClean,honestDirectMachine,StateT.run,ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.pure_map,pad,Prod.map,id_eq]
    · cases req with
      | eval =>
        have hc : c.length ≤ limit := Nat.le_trans (Nat.le_add_right _ _) ht
        erw [QMachine.closedCall_inr M,QMachine.closedCall_inr N]
        simp only [M,N,honestClean,honestDirectMachine,StateT.run,pad]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.map_bind,PMF.bind_map]
        conv_rhs =>
          rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample,PMF.map_bind,PMF.map_bind,PMF.bind_map]
        apply congrArg (PMF.bind _)
        funext x
        obtain ⟨v,st'⟩ := x
        let w := (readyValue H base.main base.bind ch st').1
        dsimp only [Function.comp_def]
        erw [Plan.run (ok w v c hc) e t, PMF.pure_map]
        simp only [WriteExecution.evalOn,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure,wireMap]
        let op : QOp W := ⟨_,e,.unitary (xorGate (honestWarmAnswer sid base foreign w v c))⟩
        erw [SenderWideFlat.closed_empty op t,closedHandler_unitary,PMF.pure_bind,PMF.pure_map,
          PMF.pure_map]
        rfl
      | program ws =>
        rcases origin with _ | _ | ⟨j,_ | _⟩
        · exact pad_pure M N _ _ e _ _ _ t rfl rfl
        · exact pad_pure M N _ _ e _ _ _ t rfl rfl
        · erw [QMachine.closedCall_inr M,QMachine.closedCall_inr N]
          by_cases h : j = sid <;> cases ws <;>
            simp only [M,N,honestClean,honestDirectMachine,StateT.run,h,ite_true,ite_false,pad,
              ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.simulate_pure,
              ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
              PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.pure_map,Prod.map,id_eq]
        · exact pad_pure M N _ _ e _ _ _ t rfl rfl
  · rintro ((⟨i,y⟩ | _ | q) | ⟨origin,req⟩) e ⟨st,front,c⟩ t ht r hr
    all_goals erw [QMachine.closedCall_inr M] at hr
    all_goals try
      simp only [M,honestDirectMachine,StateT.run,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact le_rfl
    · simp only [M,honestDirectMachine,StateT.run,ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.pure_map,
        PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hr
      rcases hr with ⟨_,_,_,_,rfl⟩
      exact le_rfl
    cases req with
    | eval =>
      simp only [M,honestDirectMachine,StateT.run,WriteExecution.evalOn,
        ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure,PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.pure_map,
        PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hr
      rcases hr with ⟨_,_,_,_,rfl⟩
      exact le_rfl
    | program ws =>
      rcases origin with _ | _ | ⟨j,_ | _⟩
      all_goals try
        simp only [M,honestDirectMachine,StateT.run,ProbOracleComp.simulate_pure,
          ProbOracleComp.runWith_pure,PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff] at hr
        subst r
        exact Nat.le_add_right _ _
      by_cases h : j = sid <;> cases ws <;>
        simp only [M,honestDirectMachine,StateT.run,h,ite_true,ite_false,
          ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.simulate_pure,
          ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
          PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.pure_map,PMF.mem_support_bind_iff,PMF.support_pure,Set.mem_singleton_iff] at hr
      all_goals try subst r; exact Nat.le_add_right _ _
      rcases hr with ⟨_,_,rfl⟩
      simp only [List.length_append,deltaBatch,List.length_map]
      exact le_of_eq (Nat.add_comm ..)

end QromOT.BatchOT.Global.CertifiedFixed
