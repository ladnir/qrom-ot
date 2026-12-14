import EchoOT.BatchOT.Global.AuthHonestLocal
import EchoOT.BatchOT.Global.AuthReceiverIdealEnd
import EchoOT.BatchOT.Global.ReceiverGlobalBound

/-! # The corrupt-receiver bound under the native authenticated setup -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.AuthReceiverBound

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver AuthenticatedLayout AuthenticatedAbsorb
open AuthReceiverReplayCaller

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

theorem distance_of_equations (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) (E : Set Bool)
    {b : ℕ} (hb : OracleComp.IsCostBounded (portCost AuthReceiverReplay.outputCost)
      (environment sid {1} A Z k z) b)
    (real_eq : Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
      A {1} Z k z = ReceiverReal.execution sid encS (environment sid {1} A Z) k z)
    (ideal_eq : Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z =
        ReceiverRuntime.execution sid encS (environment sid {1} A Z) k z) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
      A {1} Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c b b := by
  rw [real_eq, ideal_eq]
  have hp : AuthReceiverReplay.outputCost (J := LegacyCommand P) = ReceiverPublicCaller.price := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  rw [hp] at hb
  exact ReceiverGlobalBound.receiver_real_ideal sid encS keyS hS H hc
    (environment sid {1} A Z) k z E hb

/-- For the receiver corruption set, the real four-port endpoint is the
legacy receiver real execution with the same compiled caller. -/
theorem real_run_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
      A {1} Z k z = ReceiverReal.execution sid encS (environment sid {1} A Z) k z := by
  let dummy := (recvCoinsS P keyS).eval.support_nonempty.choose
  rw [AuthHonestLocal.real_exec_local sid encS keyS {1} A Z k z, OTSampleCaller.run,
    ReceiverReal.execution_eq_local sid encS keyS dummy]
  rfl

/-- Receiver distance at the actual public-query budget of the compiled caller. -/
theorem distance_of_cost (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) (E : Set Bool)
    {b : ℕ} (hb : OracleComp.IsCostBounded (portCost AuthReceiverReplay.outputCost)
      (environment sid {1} A Z k z) b) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
      A {1} Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c b b :=
  distance_of_equations sid encS keyS hS H hc A Z k z E hb
    (real_run_eq sid encS keyS A Z k z) (AuthReceiverIdealEnd.ideal_run_eq sid encS A Z k z)
/-- End-to-end receiver distance under a direct evaluation budget and a
separate budget for submitted write entries. Neither budget is a work bound. -/
theorem distance (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) (E : Set Bool)
    (calls writes : AQ → ℕ) {Q Qw : ℕ}
    (ha : ∀ q st, OracleComp.IsCostBounded (portCost (direct (evalCost (P := P))))
      (((A.machine k {1}).handle q).run st) (calls q))
    (hw : ∀ q st, OracleComp.IsCostBounded (portCost (direct (writeCost (P := P))))
      (((A.machine k {1}).handle q).run st) (writes q))
    (za : OracleComp.IsCostBounded (portCost (includingAdv (evalCost (P := P)) calls)) (Z k z) Q)
    (zw : OracleComp.IsCostBounded (portCost (includingAdv (writeCost (P := P)) writes)) (Z k z) Qw) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
      A {1} Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c (Q + Qw) (Q + Qw) :=
  distance_of_cost sid encS keyS hS H hc A Z k z E
    (environment_cost sid {1} A Z k z calls writes ha hw za zw)

end EchoOT.BatchOT.Global.AuthReceiverBound
