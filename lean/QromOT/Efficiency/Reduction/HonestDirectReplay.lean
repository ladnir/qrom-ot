import QromOT.Efficiency.Reduction.HonestReplayRun
import QromOT.Global.Sender.WideFlat

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open AuthenticatedLayout AuthReceiverReplay SessionRouting
open AuthReceiverReplayCaller (LocalL LocalR)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private def honestSwap {H : RowHiding P}
    (u : HonestDirectState H Sid × DeviceState (Wires.card W) Ref Unit) :
    Cache P Sid × Runtime W Ref (HonestPublicState H) :=
  (u.1.2.2, (u.1.1,u.1.2.1), u.2)

theorem honestDirect_closedCall (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (q : _)
    (u : HonestDirectState H Sid × DeviceState (Wires.card W) Ref Unit) :
    ((honestDirectMachine H sid encS keyS base foreign ch κ).closedCall W Ref q u).map
      (Prod.map id (honestSwap (W := W) (Ref := Ref))) =
    effectivePreparingHandler (L := LocalL P κ) (R := LocalR P) sid
      (honestPreparation H base ch) (honestLegacyRaw H sid base foreign ch)
      (honestLocalStep H base ch) q (honestSwap u) := by
  let M := honestDirectMachine H sid encS keyS base foreign ch κ
  obtain ⟨⟨st,front,replay⟩,ρ⟩ := u
  rcases q with op | ⟨((⟨i,y⟩ | _ | q) | ⟨origin, req⟩),e⟩
  · erw [QMachine.closedCall_inl M, SenderWideFlat.closed_empty, PMF.map_comp]
    rfl
  · erw [QMachine.closedCall_inr M]
    simp only [M, honestDirectMachine, honestLocalStep, StateT.run, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, effectivePreparingHandler, effectiveHandler, honestSwap,
      PMF.pure_map, Prod.map, id_eq]
  · erw [QMachine.closedCall_inr M]
    simp only [M, honestDirectMachine, honestLocalStep, StateT.run, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, effectivePreparingHandler, effectiveHandler, honestSwap,
      PMF.pure_map, Prod.map, id_eq]
  · erw [QMachine.closedCall_inr M]
    simp only [M, honestDirectMachine, honestLocalStep, StateT.run, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      effectivePreparingHandler, effectiveHandler, honestSwap, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.pure_map, Prod.map, id_eq, PMF.bind_map]
    rfl
  · cases req with
    | eval =>
      erw [QMachine.closedCall_inr M]
      simp only [M, honestDirectMachine, StateT.run, WriteExecution.evalOn,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
        ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, wireMap,
        effectivePreparingHandler, effectiveHandler, honestSwap, honestPreparation, honestLegacyRaw,
        honestWarmAnswer, PMF.map_bind, PMF.bind_map, PMF.pure_map,
        Function.comp_def, Prod.map, id_eq]
      apply congrArg (PMF.bind _)
      funext x
      let op : QOp W := ⟨_,e,.unitary (xorGate
        (honestWarmAnswer sid base foreign (Compact.PassiveReduction.readyValue H base.main base.bind ch x.2).1
          x.1 replay))⟩
      change (closedHandler (W ⊕ Empty) (.inl (op.map Function.Embedding.inl)) ρ).bind _ = _
      rw [SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_bind]
      rfl
    | program w =>
      erw [QMachine.closedCall_inr M]
      rcases origin with _ | _ | ⟨i, _ | _⟩
      · simp [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · simp [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · by_cases h : i = sid
        · simp [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run, h,
            ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
        · cases w with
          | nil =>
            simp [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run, h,
              ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
          | cons a rest =>
            simp only [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run, h,
              ↓reduceIte, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
              ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, honestPreparation, honestLegacyRaw, PMF.bind_map,
              PMF.map_bind]
            apply congrArg (PMF.bind _)
            funext x
            obtain ⟨v,s'⟩ := x
            simp only [Function.comp_apply, PMF.pure_map, Option.getD_some]
            rw [honestWarm_delta_foreign _ _ _ _ _ _ h]
            rfl
      · simp [M, honestDirectMachine, effectivePreparingHandler, honestSwap, StateT.run,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]

theorem honestDirect_replay_run (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (s : HonestPublicState H)
    {α : Type} (Y : ProbOracleComp (WidePorts P Sid W (LocalL P κ) (LocalR P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (preparingHandler (honestPreparation H base ch)
      (honestLegacyRaw H sid base foreign ch) (honestLocalStep H base ch))
      (((AuthReceiverReplay.machine (L := LocalL P κ) (R := LocalR P) sid).host W).link Y)
      (s, zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith ((honestDirectMachine H sid encS keyS base foreign ch κ).closedCall W Ref)
      Y ((s.1,s.2,[]),ρ)).map Prod.fst := by
  rw [run_preparing_replay sid _ (honestPreparation_stable H base ch)]
  symm
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (honestSwap (W := W) (Ref := Ref))
    (fun _ => True) (by intros; trivial)
  · intro q u _
    exact honestDirect_closedCall sid encS keyS H base foreign ch κ q u
  · trivial

end QromOT.BatchOT.Global.CertifiedFixed
