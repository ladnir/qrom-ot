import QromOT.Efficiency.Reduction.InlinePublic

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR ScopedCaller environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  {s : ℕ} {AQ AR : Type} {LA : ℕ → AQ → Type}

private theorem fixedTest_readOnly (sid : Sid) (keyS : ProbComp P.KeyCoins)
    (h : Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (ct : (seededFour h (fun _ => 2 * B)).State) (cf : ForeignSeed.Seed foreign (2 * Q))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : ScopedCaller P sid {0} AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) :
    readOnlyTest (senderTest sid keyS h foreign B Q ct cf A Z) κ z ch =
      ((fixedKernel keyS h B ct ch).routeCorrupt {0}).run
        (fixedCaller sid foreign Q cf (environment sid {0} A Z κ z))
        (ReceiverWide.prepare (P := P) ((environment sid {0} A Z).init κ z)) := by
  refine (readOnly_world_pure (senderTest sid keyS h foreign B Q ct cf A Z) κ z ch).trans ?_
  rw [CertifiedSender.senderRun]
  change (Sender.keyWorld P (pure ch) κ).run
    (senderProgram sid keyS h foreign B Q ct cf (environment sid {0} A Z κ z))
    (zeroExtend (ReceiverWide.prepare (P := P) ((environment sid {0} A Z).init κ z))
      (Wires.card SWork)) = _
  unfold senderProgram
  rw [FS.readChallenge_run, ProbComp.eval_pure, PMF.pure_bind]
  rfl

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub] in
private theorem inlined_legacyStep (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k) (ch : Lattice.Challenge P) :
    AuthReceiverReplayCaller.liftStep (legacyDirectStep sidCode C sid seeds ch) =
      directStep sidCode C sid seeds ch := by
  funext j st
  rcases j with ⟨i,y⟩ | _ | q
  · cases st; rfl
  · rfl
  · simp [AuthReceiverReplayCaller.liftStep, legacyDirectStep, directStep, PMF.pure_map]
    rfl

/-- The fixed-tape sender execution has the exact law of the direct stamped
QMachine linked to the original joint caller. The only public eval is the
single global raw answer on the state, including the two sparse corrections. -/
theorem senderTape_direct_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ) (t : SenderTape sidCode C B Q)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : ScopedCaller P sid {0} AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) (ghost : FS.State P) :
    readOnlyTest (senderTapeTest sidCode C sid keyS B Q t A Z) κ z ch =
      (senderDirectMachine sidCode C sid keyS
        (bankSeedTape sidCode C (senderDegrees B Q) t) ch κ).run
          (joint A {0} Z κ z) ((joint A {0} Z).init κ z) := by
  let h := target C
  let foreign := CertifiedHash.foreign sidCode C
  let seeds := bankSeedTape sidCode C (senderDegrees B Q) t
  let pair := senderTapeEquiv sidCode C B Q t
  let E := environment sid {0} A Z
  let K := fixedKernel keyS h B pair.1 ch
  let N := fixedInline keyS h (fun _ => 2 * B) pair.1 ch
  let M := senderDirectMachine sidCode C sid keyS seeds ch κ
  let ψ := ReceiverWide.prepare (P := P) (E.init κ z)
  let prog := fixedCaller sid foreign Q pair.2 (E κ z)
  let ρ := (joint A {0} Z).init κ z
  refine (fixedTest_readOnly sid keyS h foreign B Q pair.1 pair.2 A Z κ z ch).trans ?_
  refine (CertifiedSender.senderRun K prog ψ).trans ?_
  refine (fixedKernel_run_dense keyS h B pair.1 ch _ ψ).trans ?_
  refine (fixedDense_run_inline keyS h (fun _ => 2 * B) pair.1 ch _ ψ).trans ?_
  refine (CertifiedSender.senderRun N prog ψ).symm.trans ?_
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
  simp only [N, QMachine.routeCorrupt, fixedInline, senderDirectMachine,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext d
  -- Initializers agree on the four target tables. The view is only a
  -- semantic projection of the same selected seed and challenge.
  have hv : tableView ch ((d,d.initial), fixedFourTableView h (fun _ => 2 * B) pair.1) =
      directView sidCode C sid seeds ch (d,d.initial) := by
    unfold directView directTables
    rw [Function.update_self]
    rfl
  have hi := inline_legacy_run sidCode C sid keyS B Q t ch ghost κ (E κ z)
    (d,d.initial) (E.init κ z)
  have hm := congrArg (PMF.map Prod.fst) hi
  simp only [PMF.map_comp] at hm
  change (ProbOracleComp.runWith ((N.routeCorrupt {0}).closedCall (ReceiverWide.Register P (E.Reg κ)) Unit)
    prog (tableView ch ((d,d.initial), fixedFourTableView h (fun _ => 2 * B) pair.1),
      zeroExtend ψ 0)).map Prod.fst =
      (ProbOracleComp.runWith (M.closedCall ((joint A {0} Z).Reg κ) Unit)
        (joint A {0} Z κ z) (((d,d.initial),[]), zeroExtend ρ 0)).map Prod.fst
  rw [ReceiverIndependentProgramming.zeroExtend_none, ReceiverIndependentProgramming.zeroExtend_none, hv]
  refine hm.symm.trans ?_
  change (ProbOracleComp.runWith (oldHandler (L := LegacyL P κ)
      (fun st => directBase sidCode C sid seeds ch st.1) (legacyDirectStep sidCode C sid seeds ch))
      (AuthReceiverReplayCaller.narrow κ
        (((AuthReceiverReplay.machine (L := LocalL P κ) (R := LocalR P) sid).host _).link
          (joint A {0} Z κ z)))
      ((d,d.initial), zeroExtend ρ (AuthReceiverReplay.A P Sid + AuthReceiverReplay.B P))).map Prod.fst = _
  rw [AuthReceiverReplayCaller.run_narrow, inlined_legacyStep]
  exact senderDirect_replay_run sidCode C sid keyS seeds ch κ d d.initial (joint A {0} Z κ z) ρ

end QromOT.BatchOT.Global.CertifiedFixed
