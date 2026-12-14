import QromOT.Efficiency.Execution.HonestTest
import QromOT.Efficiency.Oracle.Foreign.Run

/-! # Seeded target and foreign tables in the authenticated passive reduction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplayCaller (environment)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The passive key test samples seeds in every target and foreign domain. -/
def fullySeededKeyTest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) : QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg := (seededKeyTest sid encS keyS H h A Z budget).Reg
  wires := (seededKeyTest sid encS keyS H h A Z budget).wires
  init := (seededKeyTest sid encS keyS H h A Z budget).init
  prog k z := ((seededReduction encS keyS H h (fun d => 2 * passiveHat P (fun _ => budget k) d)).host _).link
    (ForeignSeed.caller sid foreign (budget k) (environment sid ∅ A Z k z))

/-- The fully seeded test preserves the original output law, for every
law of the external key challenge. -/
theorem fully_seeded_run (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (hout : ∀ d, Nonempty (P.Out d))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) {Q Qw : ℕ}
    (hq : AuthenticatedOT.Queries sid ∅ A Z k z Q Qw) (hb : Q + Qw ≤ budget k)
    (law : ProbComp (QromOT.BatchOT.CorruptSender.Lattice.Challenge P)) :
    let D := fullySeededKeyTest sid encS keyS H h foreign A Z budget
    let D₀ := AuthHonestLocal.keyTest sid encS keyS H A Z
    (Sender.keyWorld P law k).run (D k z) (D.init k z) =
      (Sender.keyWorld P law k).run (D₀ k z) (D₀.init k z) := by
  intro D D₀
  let R := seededReduction encS keyS H h (fun d => 2 * passiveHat P (fun _ => budget k) d)
  let E := environment sid ∅ A Z
  let ρ := ReceiverWide.prepare (P := P) (E.init k z)
  let K := Sender.keyWorld P law k
  have hp : @AuthReceiverReplay.outputCost (AuthReceiverReplayCaller.LegacyCommand P) =
      @ReceiverPublicCaller.price P := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  have hE : OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) (E k z) (budget k) := by
    rw [← hp]
    exact (AuthReceiverReplayCaller.compile_cost sid ∅ A Z k z hq.replay).mono hb
  refine (QMachine.run_comp R K (ForeignSeed.caller sid foreign (budget k) (E k z)) ρ).symm.trans ?_
  refine (ForeignSeed.caller_run (R.comp K) sid foreign hout hE ρ).trans ?_
  refine (QMachine.run_comp R K (OTSampleCaller.caller sid (E k z)) ρ).trans ?_
  exact seeded_authenticated_run sid encS keyS H h A Z budget k z hq hb law

/-- The passive key advantage is exactly the advantage of the fully seeded test. -/
theorem fully_seeded_adv (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (hout : ∀ d, Nonempty (P.Out d))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) {Q Qw : ℕ}
    (hq : AuthenticatedOT.Queries sid ∅ A Z k z Q Qw) (hb : Q + Qw ≤ budget k) :
    (Sender.KeyGame P keyS).adv (fullySeededKeyTest sid encS keyS H h foreign A Z budget) k z =
      (Sender.KeyGame P keyS).adv (AuthHonestLocal.keyTest sid encS keyS H A Z) k z := by
  unfold QGame.adv
  exact congrArg₂ Game.advantage
    (fully_seeded_run sid encS keyS H h foreign hout A Z budget k z hq hb _)
    (fully_seeded_run sid encS keyS H h foreign hout A Z budget k z hq hb _)

end QromOT.BatchOT.Global.CertifiedHonest
