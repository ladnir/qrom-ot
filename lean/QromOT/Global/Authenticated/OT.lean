import QromOT.Global.Authenticated.Honest.Cost
import QromOT.Global.Authenticated.Sender.Cost
import QromOT.Global.Authenticated.Simulator
import QromOT.Global.Authenticated.Honest.Bound
import QromOT.Global.Authenticated.Sender.Bound
import QromOT.Global.Authenticated.Receiver.Bound
import QromOT.Global.Oracle.AuthNativeReceiverTrace
import QromOT.Global.Authenticated.Sender.Trace

/-! # Four-round OT in the authenticated global quantum random oracle

One machine simulates all static corruption sets against the same wrapped
ideal OT. The joint caller may use the shared oracle before inputs, during
withholding and after delivery. Each submitted programming entry costs one
extra basis read in the proof. The wrapper itself is unrestricted.

This is a pointwise reduction. It exposes the two actual key distinguishers.
A bound on the work and advice of those tests is a separate requirement
for invoking computational hardness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthenticatedOT
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplayCaller
open AuthenticatedReceiver (RealAdv IdealAdv)
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Per-context error at a total replay query allowance of `b`. The dependent
type of the environment records the outside positions for each corruption set. -/
def bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound) (p c : ℝ)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) (b : ℕ) : ℝ :=
  if h : C = ∅ then
    ((Sender.KeyGame P keyS).adv (AuthHonestLocal.keyTest sid encS keyS H A (h ▸ Z)) k z : ℝ) +
      Passive.εP P S H b b
  else if h : C = {0} then
    ((Sender.KeyGame P keyS).adv (AuthSender.keyTest sid encS keyS A (h ▸ Z)) k z : ℝ) +
      OTSecurity.senderLoss b p + OTSecurity.firstLoss P b
  else if C = {1} then Receiver.Case.clippedReceiverBound H c b b
  else 0

/-- The native execution bound for the explicitly constructed simulator. -/
theorem simulator_bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : OTSecurity.Assumptions encS keyS cfg H p)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) (Q Qw : ℕ) (c : ℝ)
    (hc : 0 < c) (hq : Queries sid C A Z k z Q Qw) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
        A C Z k z) true).toReal -
      ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
        (simulator sid encS keyS cfg H A) C Z k z) true).toReal| ≤
      bound sid encS keyS H h.sound p c A C Z k z (Q + Qw) := by
  have casesC : ∀ D : Finset (Fin 2), D = ∅ ∨ D = {0} ∨ D = {1} ∨ D = Finset.univ := by decide
  rcases casesC C with rfl | rfl | rfl | rfl
  · exact AuthHonestLocal.honest_bound sid encS keyS H h.sound h.keyLaw h.encLaw
      h.format h.tails A Z k z _ hq.replay
  · exact AuthSender.per_context sid encS keyS cfg H h A Z k z _
      (compile_cost sid {0} A Z k z hq.replay)
  · have hR := AuthReceiverBound.distance_of_cost sid encS keyS h.encLaw H hc A Z k z {true}
      (compile_cost sid {1} A Z k z hq.replay)
    simp only [PMF.toOuterMeasure_apply_singleton] at hR
    exact hR
  · rw [AuthenticatedBoth.exactExecution sid encS keyS A Z k z]
    change |(_ : ℝ) - _| ≤ (0 : ℝ)
    exact (abs_sub_le_iff.mpr ⟨by exact sub_self _ |>.le,by exact sub_self _ |>.le⟩)

/-- One simulator for every scoped environment and static corruption set.
The query and write allowances refer only to the real joint caller. -/
theorem exists_simulator_all (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : OTSecurity.Assumptions encS keyS cfg H p) :
    ∀ A : RealAdv P sid AQ AR LA, ∃ S : IdealAdv P sid AQ AR LA,
      ∀ (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
        (k : ℕ) (z : List Bool) (Q Qw : ℕ) (c : ℝ),
        0 < c → Queries sid C A Z k z Q Qw →
        |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
            A C Z k z) true).toReal -
          ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
            S C Z k z) true).toReal| ≤
          bound sid encS keyS H h.sound p c A C Z k z (Q + Qw) := by
  intro A
  exact ⟨simulator sid encS keyS cfg H A, simulator_bound sid encS keyS cfg H h A⟩

end QromOT.BatchOT.Global.AuthenticatedOT
