import QromOT.Efficiency.Reduction.Sender
import QromOT.Efficiency.Execution.HonestFull

set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Compact
open QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplayCaller (environment)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Preserve the passive controller coins and the initially empty local patch.
The only change is to fix the four backend seeds before execution. -/
noncomputable def fixedHonestReduction (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (c : Dom4 → ℕ) (ct : (seededFour h c).State) :=
  { CertifiedHonest.seededReduction encS keyS H h c with
    init := do
      let coins ← (PassiveReduction.controller encS keyS H).init
      pure ((none, (ct.2.1, ((), ct.2.2))), (coins, ct.1)) }

/-- Independent target draws in the passive reducer's order. -/
noncomputable def honestSeedDraw (h : Seeded.Hashes P) (c : Dom4 → ℕ) :
    ProbComp (seededFour h c).State := do
  let cb ← (sBind h (c .packet)).init
  let cm ← (sMain h (c .main)).init
  let cc ← (sChal h (c .challenge)).init
  let cf ← (sFirst h (c .first)).init
  pure ((cm, cb), (cf, cc))
omit [Session Sid] [DecidableEq Sid] [Nonempty P.RowPub] in
theorem honest_init_mixture (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (c : Dom4 → ℕ) :
    (CertifiedHonest.seededReduction encS keyS H h c).init.eval =
      (honestSeedDraw h c).eval.bind fun ct =>
        (fixedHonestReduction encS keyS H h c ct).init.eval := by
  simp only [CertifiedHonest.seededReduction, CertifiedHonest.seededFront, seededPassiveRed,
    seededHashes, withHashes, PassiveReduction.withOracle, fixedHonestReduction,
    QMachine.comp, QMachine.Parallel.pair, QMachine.Parallel.keepRight,
    QMachine.liftRight, ChallengePatch.controller, PassiveReads.controller,
    honestSeedDraw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1
  funext cb
  congr 1
  funext cm
  rw [PMF.bind_comm]
  congr 1
  funext cc
  rw [PMF.bind_comm]

omit [Session Sid] [DecidableEq Sid] [Nonempty P.RowPub] in
theorem run_fixedHonestReduction {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (h : Seeded.Hashes P) (c : Dom4 → ℕ) (K : CorruptSender.Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (ReceiverExchange.RSpec4 P)) β)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((CertifiedHonest.seededReduction encS keyS H h c).comp
      (readOnlyInput (ι := Sender.KeyQ) K)).run Y ρ =
      (honestSeedDraw h c).eval.bind fun ct =>
        ((fixedHonestReduction encS keyS H h c ct).comp
          (readOnlyInput (ι := Sender.KeyQ) K)).run Y ρ := by
  let R := CertifiedHonest.seededReduction encS keyS H h c
  let K' := readOnlyInput (ι := Sender.KeyQ) K
  let F := fixedHonestReduction encS keyS H h c
  have hi : (R.comp K').init.eval =
      (honestSeedDraw h c).eval.bind fun ct => ((F ct).comp K').init.eval := by
    change (do let x ← pure K; let r ← R.init; pure (r,x)).eval =
      (honestSeedDraw h c).eval.bind fun ct =>
        (do let x ← pure K; let r ← (F ct).init; pure (r,x)).eval
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg (fun μ => μ.bind fun r => PMF.pure (r,K))
      (honest_init_mixture encS keyS H h c) |>.trans (PMF.bind_bind ..)
  change (R.comp K').run Y ρ = (honestSeedDraw h c).eval.bind
    (fun ct => ((F ct).comp K').run Y ρ)
  rw [QMachine.run_eq_bind, hi, PMF.bind_bind]
  congr 1
  funext ct
  rw [QMachine.run_eq_bind]
  rfl

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

abbrev honestDegrees (P : Params) (budget : ℕ → ℕ) (k : ℕ) :=
  fun d => 2 * passiveHat P (fun _ => budget k) d

noncomputable def honestTest (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (H : RowHiding P) (h : Seeded.Hashes P)
    (foreign : ForeignSeed.Hashes P Sid) (budget : ℕ → ℕ)
    (ct : ∀ k, (seededFour h (honestDegrees P budget k)).State)
    (cf : ∀ k, ForeignSeed.Seed foreign (2 * budget k))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec :=
  { CertifiedHonest.fullySeededKeyTest sid encS keyS H h foreign A Z budget with
    prog := fun k z =>
      ((fixedHonestReduction encS keyS H h (honestDegrees P budget k) (ct k)).host _).link
        (fixedCaller sid foreign (budget k) (cf k) (environment sid ∅ A Z k z)) }

variable (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
  (H : RowHiding P) (h : Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
  (budget : ℕ → ℕ) (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
  (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
  (k : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P)

private theorem honest_seeded_readOnly :
    let E := environment sid ∅ A Z
    let ρ := ReceiverWide.prepare (P := P) (E.init k z)
    readOnlyTest (CertifiedHonest.fullySeededKeyTest sid encS keyS H h foreign A Z budget) k z ch =
      ((CertifiedHonest.seededReduction encS keyS H h (honestDegrees P budget k)).comp
        (readOnlyInput (ι := Sender.KeyQ) ch)).run
        (ForeignSeed.caller sid foreign (budget k) (E k z)) ρ := by
  intro E ρ
  exact (QMachine.run_comp _ _ _ _).symm

private theorem honest_fixed_readOnly
    (ct : ∀ k, (seededFour h (honestDegrees P budget k)).State)
    (cf : ∀ k, ForeignSeed.Seed foreign (2 * budget k)) :
    let E := environment sid ∅ A Z
    let ρ := ReceiverWide.prepare (P := P) (E.init k z)
    readOnlyTest (honestTest sid encS keyS H h foreign budget ct cf A Z) k z ch =
      ((fixedHonestReduction encS keyS H h (honestDegrees P budget k) (ct k)).comp
        (readOnlyInput (ι := Sender.KeyQ) ch)).run
        (fixedCaller sid foreign (budget k) (cf k) (E k z)) ρ := by
  intro E ρ
  exact (QMachine.run_comp _ _ _ _).symm

/-- Fix the degree-specific target and foreign banks at the tested security
parameter. The choice at other parameters does not enter this execution. -/
theorem honest_readOnly_mixture
    (targetDefault : ∀ j, (seededFour h (honestDegrees P budget j)).State)
    (foreignDefault : ∀ j, ForeignSeed.Seed foreign (2 * budget j)) :
    readOnlyTest (CertifiedHonest.fullySeededKeyTest sid encS keyS H h foreign A Z budget) k z ch =
      (ProbComp.uniform (ForeignSeed.Seed foreign (2 * budget k))).eval.bind fun cf =>
        (honestSeedDraw h (honestDegrees P budget k)).eval.bind fun ct =>
          readOnlyTest (honestTest sid encS keyS H h foreign budget
            (Function.update targetDefault k ct) (Function.update foreignDefault k cf) A Z) k z ch := by
  let E := environment sid ∅ A Z
  let ρ := ReceiverWide.prepare (P := P) (E.init k z)
  let R := CertifiedHonest.seededReduction encS keyS H h (honestDegrees P budget k)
  let K := readOnlyInput (ι := Sender.KeyQ) ch
  refine (honest_seeded_readOnly sid encS keyS H h foreign budget A Z k z ch).trans ?_
  refine (run_foreign_draw (R.comp K) sid foreign (budget k) (E k z) ρ).trans ?_
  apply congrArg (PMF.bind _)
  funext cf
  refine (run_fixedHonestReduction encS keyS H h (honestDegrees P budget k)
    ch (fixedCaller sid foreign (budget k) cf (E k z)) ρ).trans ?_
  apply congrArg (PMF.bind _)
  funext ct
  have hfix := honest_fixed_readOnly sid encS keyS H h foreign budget A Z k z ch
    (Function.update targetDefault k ct) (Function.update foreignDefault k cf)
  rw [hfix]
  simp only [Function.update_self]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
