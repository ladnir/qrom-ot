import QromOT.Efficiency.Reduction.HonestLegacyRun

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open CertifiedHash AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplay AuthReceiverReplayCaller

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {s : ℕ} {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- The original honest fixed-tape reduction and the direct stamped machine
execute the same joint environment on each fixed lattice challenge. -/
theorem honestTape_direct_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (budget : ℕ → ℕ)
    (t : ∀ k, HonestTape sidCode C (honestDegrees P budget k) (budget k))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (κ : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P) :
    let c := honestDegrees P budget κ
    let seeds := honestTapeEquiv sidCode C c (budget κ) (t κ)
    readOnlyTest (honestTapeTest sidCode C sid encS keyS H budget t A Z) κ z ch =
      (honestDirectMachine H sid encS keyS (honestFixedTables (target C) c seeds.1)
        (unpack (ForeignSeed.table (foreign sidCode C) seeds.2)) ch κ).run
          (joint A ∅ Z κ z) ((joint A ∅ Z).init κ z) := by
  intro c seeds
  let E := environment sid ∅ A Z
  let base := honestFixedTables (target C) c seeds.1
  let F := unpack (ForeignSeed.table (foreign sidCode C) seeds.2)
  let M := honestPlaced encS keyS H base ch κ
  let N := honestDirectMachine H sid encS keyS base F ch κ
  let Ψ := ReceiverWide.prepare (P := P) (E.init κ z)
  let prog := ReceiverPublicCaller.caller sid F (E κ z)
  let ρ := (joint A ∅ Z).init κ z
  let ghost : FS.State P := (FS.protocol P encS keyS κ ∅).init.eval.support_nonempty.choose
  refine (honestTape_adapter_run sidCode C sid encS keyS H budget t A Z κ z ch).trans ?_
  refine (honestPlaced_run encS keyS H base ch κ prog Ψ).symm.trans ?_
  change M.run prog Ψ = N.run (joint A ∅ Z κ z) ρ
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
  have hi : M.init.eval = (coins encS keyS H).eval.map (fun s =>
      (PassiveReads.stateMap (none,honestTab base), (Sum.inl s : State H),(base.main,base.bind),ch)) := by
    simp only [M, honestPlaced, QMachine.place, honestAdapterMachine, QMachine.comp,
      QMachine.liftRight, frozen, fixedGroupedCore, controller, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    rw [← PMF.bind_pure_comp]
    rfl
  have hn : N.init.eval = (coins encS keyS H).eval.map (fun s =>
      ((Sum.inl s : State H), (none : PassiveReads.Cache P), ([] : Cache P Sid))) := by
    exact ProbComp.eval_map _ _
  rw [hi, hn, PMF.bind_map, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext u
  have h := honest_legacy_run sid encS keyS H base F ch κ ghost (E κ z)
    (.inl u,none) (fun h => by cases h) (E.init κ z)
  have hm := congrArg (PMF.map Prod.fst) h
  rw [PMF.map_comp] at hm
  change (ProbOracleComp.runWith (M.closedCall (ReceiverWide.Register P (E.Reg κ)) Unit)
    prog ((PassiveReads.stateMap (none,honestTab base),(.inl u : State H),(base.main,base.bind),ch),
      zeroExtend Ψ 0)).map Prod.fst =
      (ProbOracleComp.runWith (N.closedCall ((joint A ∅ Z).Reg κ) Unit)
        (joint A ∅ Z κ z) (((.inl u : State H),none,[]), zeroExtend ρ 0)).map Prod.fst
  rw [ReceiverIndependentProgramming.zeroExtend_none, ReceiverIndependentProgramming.zeroExtend_none]
  refine hm.symm.trans ?_
  change (ProbOracleComp.runWith (preparingHandler (L := LegacyL P κ)
      (honestPreparation H base ch) (honestLegacyRaw H sid base F ch) (honestLegacyStep H base ch))
      (narrow κ (((AuthReceiverReplay.machine (L := LocalL P κ) (R := LocalR P) sid).host _).link
          (joint A ∅ Z κ z)))
      ((.inl u,none), zeroExtend ρ (AuthReceiverReplay.A P Sid + AuthReceiverReplay.B P))).map Prod.fst = _
  rw [run_preparing_narrow, lift_honestLegacyStep]
  exact honestDirect_replay_run sid encS keyS H base F ch κ (.inl u,none) (joint A ∅ Z κ z) ρ

end QromOT.BatchOT.Global.CertifiedFixed
