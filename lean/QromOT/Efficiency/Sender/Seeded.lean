import QromOT.Efficiency.Sender.ReplayBudget
import QromOT.Security.FiatShamir.FSSeededTests

/-! Replace the sender test's uniform target tables with coefficient samplers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CorruptSender
open FS.KeyMemory (sampleMachine)
open AuthReceiverReplayCaller (ScopedCaller environment)
open OracleComp (IsCostBounded)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The combined reads bound implies the same bound at each individual table. -/
theorem each_domain {W α : Type}
    (p : ProbOracleComp (QPorts W (FS.KeyMemory.FourL P) (FS.KeyMemory.FourR P)) α) {B : ℕ}
    (h : IsCostBounded (portCost (fun _ => 1)) p B) (d : FS.Domains.Dom4) :
    IsCostBounded (portCost (FS.Domains.fourCost d)) p B := by
  refine h.of_le ?_
  rintro (_ | _ | ⟨((q | q) | (q | q)),e⟩)
  · exact le_rfl
  · exact le_rfl
  all_goals cases d <;> first | exact Nat.zero_le _ | exact le_rfl

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The four seeded target tables reproduce the dense test's acceptance law
under each challenge distribution and the original advice. -/
theorem seeded_target_bit {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (law : ProbComp (Lattice.Challenge P)) (hash : FS.Seeded.Hashes P) (B : ℕ)
    (Y : ProbOracleComp (QPorts W (FS.CutLend P) (FS.CutReply P)) Bool)
    (hY : ∀ ch, IsCostBounded (portCost (fun _ => 1)) (((sampleMachine keyS ch).host W).link Y) B)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (((Sender.keyWorld P law k).run (FS.Seeded.seededKeyProgram keyS hash (fun _ => 2 * B) Y)
      (zeroExtend ρ (Wires.card FS.Seeded.SWork))) true).toReal =
    (((Sender.keyWorld P law k).run (FS.keyProgram encS keyS k Y) ρ) true).toReal := by
  rw [FS.Seeded.seededKeyProgram_run keyS k law hash (fun _ => B) Y
    (fun ch d => each_domain _ (hY ch) d) ρ]
  exact (FS.KeyMemory.keyProgramC_run hpad encS keyS k law Y ρ).trans
    (FS.nativeKeyTrial encS keyS k Y ρ law).symm

variable {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.RowPub]

/-- Replace the target backend and preserve the foreign law of the compiled caller. -/
def targetSeededTest (s : Sid) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P) (B : ℕ)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg k := ReceiverWide.Register P ((environment s {0} A Z).Reg k) ⊕ FS.Seeded.SWork
  wires _ := inferInstance
  init k z := zeroExtend (ReceiverWide.prepare ((environment s {0} A Z).init k z))
    (Wires.card FS.Seeded.SWork)
  prog k z := FS.Seeded.seededKeyProgram keyS hash (fun _ => 2 * B)
    (cutCaller s (environment s {0} A Z k z))

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem targetSeededTest_one_read (s : Sid) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (B : ℕ) (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (targetSeededTest s keyS hash B A Z k z) 1 :=
  FS.readChallenge_once _

theorem targetSeededTest_adv (s : Sid) (hpad : ∀ x : P.Pad, x+x=0)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQT : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    let B := activation P * (4 * (Q + Qw + N))
    (Sender.KeyGame P keyS).adv (targetSeededTest s keyS hash B A Z) k z =
    (Sender.KeyGame P keyS).adv (AuthSender.keyTest s encS keyS A Z) k z := by
  intro B
  apply NNReal.eq
  simp only [QGame.adv, QWorld.dist, Game.coe_advantage, Game.coe_succProbability]
  exact congrArg abs (congrArg₂ (· - ·)
    (seeded_target_bit hpad encS keyS k _ hash B _ (fun ch =>
      actual_target_reads s keyS ch A Z k z hQT hN) _)
    (seeded_target_bit hpad encS keyS k _ hash B _ (fun ch =>
      actual_target_reads s keyS ch A Z k z hQT hN) _))

end QromOT.BatchOT.Global.CertifiedSender
