import QromOT.Efficiency.Sender.Route
import QromOT.Efficiency.Oracle.Foreign.Run

/-! The native sender challenge test with seeded target and foreign tables. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CorruptSender
open AuthReceiverReplayCaller (ScopedCaller environment)
open OracleComp (IsCostBounded)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- Read one vector challenge, then draw both target and foreign seeds. -/
def seededProgram {W : Type} (s : Sid) (keyS : ProbComp P.KeyCoins)
    (hash : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) Bool) :=
  FS.Seeded.seededKeyProgram keyS hash (fun _ => 2 * B)
    (ProbOracleComp.simulate FS.senderCall (ForeignSeed.caller s foreign Q Y))

theorem seeded_program_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (s : Sid) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (foreign : ForeignSeed.Hashes P Sid) (hout : ∀ d, Nonempty (P.Out d)) (B Q : ℕ)
    (k : ℕ) (law : ProbComp (Lattice.Challenge P))
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) Bool)
    (hY : IsCostBounded (portCost ReceiverPublicCaller.price) Y Q)
    (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    (Sender.keyWorld P law k).run (seededProgram s keyS hash foreign B Q Y)
      (zeroExtend ρ (Wires.card FS.Seeded.SWork)) =
    (Sender.keyWorld P law k).run
      (FS.Seeded.seededKeyProgram keyS hash (fun _ => 2 * B) (cutCaller s Y))
      (zeroExtend ρ (Wires.card FS.Seeded.SWork)) := by
  unfold seededProgram FS.Seeded.seededKeyProgram
  rw [FS.readChallenge_run, FS.readChallenge_run]
  apply congrArg (PMF.bind _)
  funext ch
  let M := FS.Seeded.seededKernel keyS hash (fun _ => 2 * B) ch
  have hm := ForeignSeed.caller_run (M.routeCorrupt {0}) s foreign hout hY ρ
  rw [senderRun, senderRun] at hm
  exact hm

variable {AQ AR : Type} {LA : ℕ → AQ → Type} [Nonempty P.RowPub]

def seededTest (s : Sid) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (foreign : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg k := ReceiverWide.Register P ((environment s {0} A Z).Reg k) ⊕ FS.Seeded.SWork
  wires _ := inferInstance
  init k z := zeroExtend (ReceiverWide.prepare ((environment s {0} A Z).init k z))
    (Wires.card FS.Seeded.SWork)
  prog k z := seededProgram s keyS hash foreign B Q (environment s {0} A Z k z)

theorem seededTest_one_read (s : Sid) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (foreign : ForeignSeed.Hashes P Sid) (B Q : ℕ)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (seededTest s keyS hash foreign B Q A Z k z) 1 :=
  FS.readChallenge_once _

omit [Nonempty P.RowPub] in
/-- The seeded foreign caller has the same pathwise bound on target imports.
Its classical seed draw uses no target oracle evaluation. -/
theorem seeded_caller_reads {W α : Type} (s : Sid) (foreign : ForeignSeed.Hashes P Sid)
    (Q : ℕ) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) {N : ℕ}
    (h : IsCostBounded (portCost (fun _ => 1)) Y N)
    (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    IsCostBounded (portCost (fun _ => 1))
      (((FS.KeyMemory.sampleMachine keyS ch).host _).link
        (ProbOracleComp.simulate FS.senderCall (ForeignSeed.caller s foreign Q Y)))
      (activation P * (4 * N)) := by
  apply target_reads
  apply senderCall_all
  unfold ForeignSeed.caller
  rw [← Nat.zero_add (4 * N)]
  apply IsCostBounded.bind (n := 0) (m := 4 * N)
  · exact (ProbOracleComp.isCostBounded_sample (fun q => portCost (fun _ => 1) (.inr q)) _).of_le
      (fun q => by cases q <;> exact le_rfl)
  · intro c
    exact public_compile_all s _ Y h

omit [Nonempty P.RowPub] in
theorem seeded_actual_target_reads (s : Sid) (foreign : ForeignSeed.Hashes P Sid)
    (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQT : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    IsCostBounded (portCost (fun _ => 1))
      (((FS.KeyMemory.sampleMachine keyS ch).host _).link
        (ProbOracleComp.simulate FS.senderCall
          (ForeignSeed.caller s foreign (Q + Qw) (environment s {0} A Z k z))))
      (activation P * (4 * (Q + Qw + N))) :=
  seeded_caller_reads s foreign (Q + Qw) _ (environment_all s A Z k z hQT hN) keyS ch

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Replacing both banks preserves the exact key advantage used by the native sender bound. -/
theorem seededTest_adv (s : Sid) (hpad : ∀ x : P.Pad, x+x=0)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (hash : FS.Seeded.Hashes P)
    (foreign : ForeignSeed.Hashes P Sid) (hout : ∀ d, Nonempty (P.Out d))
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQT : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    let B := activation P * (4 * (Q + Qw + N))
    (Sender.KeyGame P keyS).adv (seededTest s keyS hash foreign B (Q + Qw) A Z) k z =
    (Sender.KeyGame P keyS).adv (AuthSender.keyTest s encS keyS A Z) k z := by
  intro B
  refine Eq.trans ?_ (targetSeededTest_adv s hpad encS keyS hash A Z k z hQT hN)
  apply NNReal.eq
  simp only [QGame.adv, QWorld.dist, Game.coe_advantage, Game.coe_succProbability]
  have henv := AuthReceiverReplayCaller.compile_cost s {0} A Z k z hQT
  have price : @ReceiverPublicCaller.price P = AuthReceiverReplay.outputCost := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  have he : IsCostBounded (portCost ReceiverPublicCaller.price) (environment s {0} A Z k z) (Q + Qw) := by
    rw [price]
    exact henv
  have e (law : ProbComp (Lattice.Challenge P)) := seeded_program_run s keyS hash foreign hout B
    (Q + Qw) k law (environment s {0} A Z k z) he
    (ReceiverWide.prepare ((environment s {0} A Z).init k z))
  exact congrArg abs (congrArg₂ (· - ·)
    (congrArg (fun p : PMF Bool => (p true).toReal) (e _))
    (congrArg (fun p : PMF Bool => (p true).toReal) (e _)))

end QromOT.BatchOT.Global.CertifiedSender
