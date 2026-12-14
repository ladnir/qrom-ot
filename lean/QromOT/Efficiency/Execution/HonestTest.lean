import QromOT.Efficiency.Execution.HonestSeeded
import QromOT.Global.Authenticated.Honest.Bound

/-! # The target-seeded authenticated passive key test has the acceptance law -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplayCaller (environment)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev registerOf {O ι ι' : Type} {L R : ι → Type} {L' R' : ι' → Type}
    (_ : QMachine O L R L' R') := O

/-- The authenticated passive key test with seeded target tables. The caller
is still the compiled caller, including the independent foreign baseline. -/
def seededKeyTest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) : QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg k := ReceiverWide.Register P ((environment sid ∅ A Z).Reg k) ⊕
    registerOf (seededReduction encS keyS H h (fun d => 2 * passiveHat P (fun _ => budget k) d))
  wires _ := inferInstance
  init k z := zeroExtend (ReceiverWide.prepare ((environment sid ∅ A Z).init k z)) (Wires.card _)
  prog k z := ((seededReduction encS keyS H h (fun d => 2 * passiveHat P (fun _ => budget k) d)).host _).link
    (OTSampleCaller.caller sid (environment sid ∅ A Z k z))

/-- The target-seeded test preserves the original authenticated passive
test's output law on every law of the key challenge. -/
theorem seeded_authenticated_run (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) {Q Qw : ℕ}
    (hq : AuthenticatedOT.Queries sid ∅ A Z k z Q Qw) (hb : Q + Qw ≤ budget k)
    (law : ProbComp (QromOT.BatchOT.CorruptSender.Lattice.Challenge P)) :
    let D := seededKeyTest sid encS keyS H h A Z budget
    let D₀ := AuthHonestLocal.keyTest sid encS keyS H A Z
    (Sender.keyWorld P law k).run (D k z) (D.init k z) =
      (Sender.keyWorld P law k).run (D₀ k z) (D₀.init k z) := by
  intro D D₀
  let R := seededReduction encS keyS H h (fun d => 2 * passiveHat P (fun _ => budget k) d)
  let E := environment sid ∅ A Z
  let Y := OTSampleCaller.caller sid (E k z)
  let ρ := ReceiverWide.prepare (P := P) (E.init k z)
  let K := Sender.keyWorld P law k
  have hY d := (authenticated_domain_cost sid A Z k z hq d).mono hb
  have hL : K.run (D k z) (D.init k z) = (R.comp K).run Y ρ :=
    (QMachine.run_comp R K Y ρ).symm
  rw [hL, seeded_target_run encS keyS H h law k Y hY ρ]
  refine (QMachine.run_comp_assoc eagerFront (Passive.Key.R0P P encS keyS H) K Y ρ).trans ?_
  refine (QMachine.run_comp eagerFront _ Y ρ).trans ?_
  exact QMachine.run_comp (Passive.Key.R0P P encS keyS H) K _ _

end QromOT.BatchOT.Global.CertifiedHonest
