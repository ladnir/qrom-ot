import QromOT.Efficiency.Sender.OneRow

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open QromOT.BatchOTq AuthenticatedLayout
open AuthReceiverReplayCaller (ScopedCaller environment)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- Keep all four handlers and fix only their joint initial seed. -/
noncomputable def fixedFour (H : Seeded.Hashes P) (k : Dom4 → ℕ) (c : (seededFour H k).State) :=
  { seededFour H k with init := pure c }

noncomputable def fixedKernel (keyS : ProbComp P.KeyCoins) (H : Seeded.Hashes P) (B : ℕ)
    (c : (seededFour H (fun _ => 2 * B)).State)
    (ch : CorruptSender.Lattice.Challenge P) :=
  { seededKernel keyS H (fun _ => 2 * B) ch with
    init := do
      let st ← (KeyMemory.sampleMachine keyS ch).init
      pure (st, c) }

/-- Freeze the public bank without changing the caller or any of its writes. -/
noncomputable def fixedCaller {W β : Type} (s : Sid) (F : ForeignSeed.Hashes P Sid)
    (Q : ℕ) (c : ForeignSeed.Seed F (2 * Q))
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) β) :=
  ReceiverPublicCaller.caller s (unpack (ForeignSeed.table F c)) Y

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem run_foreign_draw {W O Ref β : Type} [Wires W] [Wires O] [Fintype Ref]
    [DecidableEq Ref] (M : ForeignSeed.TargetMachine P O)
    (s : Sid) (F : ForeignSeed.Hashes P Sid) (Q : ℕ)
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) β)
    (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    M.run (ForeignSeed.caller s F Q Y) ρ =
      (ProbComp.uniform (ForeignSeed.Seed F (2 * Q))).eval.bind fun c =>
        M.run (fixedCaller s F Q c Y) ρ := by
  simp only [QMachine.run_eq_closedCall, ForeignSeed.caller, fixedCaller,
    ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  exact PMF.bind_comm ..

omit [Session Sid] [DecidableEq Sid] in
theorem run_fixedKernel {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (H : Seeded.Hashes P) (B : ℕ)
    (ch : CorruptSender.Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (seededKernel keyS H (fun _ => 2 * B) ch).run Y ρ =
      (seededFour H (fun _ => 2 * B)).init.eval.bind fun c =>
        (fixedKernel keyS H B c ch).run Y ρ := by
  simp only [QMachine.run_eq_bind, seededKernel, fixedKernel, QMachine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rfl

/-- Same external vector port and same initialized quantum state as the seeded
sender test. The two target/foreign banks now come from fixed advice. -/
noncomputable def senderProgram {W : Type} (s : Sid) (keyS : ProbComp P.KeyCoins)
    (H : Seeded.Hashes P) (F : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (ct : (seededFour H (fun _ => 2 * B)).State) (cf : ForeignSeed.Seed F (2 * Q))
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) Bool) :=
  readChallenge fun ch => ((fixedKernel keyS H B ct ch).host _).link
    (ProbOracleComp.simulate senderCall (fixedCaller s F Q cf Y))

variable {AQ AR : Type} {LA : ℕ → AQ → Type} [Nonempty P.RowPub]

noncomputable def senderTest (s : Sid) (keyS : ProbComp P.KeyCoins)
    (H : Seeded.Hashes P) (F : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (ct : (seededFour H (fun _ => 2 * B)).State) (cf : ForeignSeed.Seed F (2 * Q))
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec :=
  { CertifiedSender.seededTest s keyS H F B Q A Z with
    prog := fun k z => senderProgram s keyS H F B Q ct cf (environment s {0} A Z k z) }

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.OutSeed] [Nonempty P.RowPub] in
theorem readOnly_world_pure
    (D : QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec P))
    (k : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P) :
    readOnlyTest D k z ch = (Sender.keyWorld P (pure ch) k).run (D k z) (D.init k z) := by
  symm
  have h := CertifiedSender.key_readOnly (pure ch) D k z
  rw [ProbComp.eval_pure, PMF.pure_bind] at h
  exact h

variable (s : Sid) (keyS : ProbComp P.KeyCoins)
  (H : Seeded.Hashes P) (F : ForeignSeed.Hashes P Sid) (B Q : ℕ)
  (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
  (k : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P)

private theorem seeded_readOnly :
    let E := environment s {0} A Z
    let ρ := ReceiverWide.prepare (P := P) (E.init k z)
    readOnlyTest (CertifiedSender.seededTest s keyS H F B Q A Z) k z ch =
      (seededKernel keyS H (fun _ => 2 * B) ch).run
        (ProbOracleComp.simulate senderCall (ForeignSeed.caller s F Q (E k z))) ρ := by
  intro E ρ
  refine (readOnly_world_pure (CertifiedSender.seededTest s keyS H F B Q A Z) k z ch).trans ?_
  change (Sender.keyWorld P (pure ch) k).run (FS.Seeded.seededKeyProgram keyS H
    (fun _ => 2 * B) (ProbOracleComp.simulate senderCall (ForeignSeed.caller s F Q (E k z))))
    (zeroExtend ρ (Wires.card SWork)) = _
  unfold FS.Seeded.seededKeyProgram
  rw [FS.readChallenge_run, ProbComp.eval_pure, PMF.pure_bind]
  rfl

private theorem fixed_readOnly
    (ct : (seededFour H (fun _ => 2 * B)).State) (cf : ForeignSeed.Seed F (2 * Q)) :
    let E := environment s {0} A Z
    let ρ := ReceiverWide.prepare (P := P) (E.init k z)
    readOnlyTest (senderTest s keyS H F B Q ct cf A Z) k z ch =
      (fixedKernel keyS H B ct ch).run
        (ProbOracleComp.simulate senderCall (fixedCaller s F Q cf (E k z))) ρ := by
  intro E ρ
  refine (readOnly_world_pure (senderTest s keyS H F B Q ct cf A Z) k z ch).trans ?_
  change (Sender.keyWorld P (pure ch) k).run
    (senderProgram s keyS H F B Q ct cf (E k z)) (zeroExtend ρ (Wires.card SWork)) = _
  unfold senderProgram
  rw [FS.readChallenge_run, ProbComp.eval_pure, PMF.pure_bind]
  rfl

theorem sender_readOnly_mixture :
    readOnlyTest (CertifiedSender.seededTest s keyS H F B Q A Z) k z ch =
      (seededFour H (fun _ => 2 * B)).init.eval.bind fun ct =>
        (ProbComp.uniform (ForeignSeed.Seed F (2 * Q))).eval.bind fun cf =>
          readOnlyTest (senderTest s keyS H F B Q ct cf A Z) k z ch := by
  let E := environment s {0} A Z
  let ρ := ReceiverWide.prepare (P := P) (E.init k z)
  refine (seeded_readOnly s keyS H F B Q A Z k z ch).trans ?_
  refine (run_fixedKernel keyS H B ch _ ρ).trans (congrArg (PMF.bind _) (funext ?_))
  intro ct
  refine (CertifiedSender.senderRun (fixedKernel keyS H B ct ch) _ ρ).symm.trans ?_
  refine (run_foreign_draw _ s F Q (E k z) ρ).trans (congrArg (PMF.bind _) (funext ?_))
  intro cf
  exact (CertifiedSender.senderRun (fixedKernel keyS H B ct ch) _ ρ).trans
    (fixed_readOnly s keyS H F B Q A Z k z ch ct cf).symm

end QromOT.BatchOT.Global.CertifiedFixed
