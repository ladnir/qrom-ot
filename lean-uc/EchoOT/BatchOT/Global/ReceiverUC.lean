import EchoOT.BatchOT.Global.ReceiverDummyReal
import EchoOT.BatchOT.Global.ReceiverDummyIdeal
import EchoOT.BatchOT.Global.ReceiverDummyCostsByCaller

/-! # Corrupt-receiver security for arbitrary public quantum adversaries

The real and ideal experiments use CSLib's global execution semantics. Both
clients can query the same public oracle; an authorized ideal endpoint can
additionally install a binding. The simulator is chosen from the adversary
before the environment, its advice, the observation event, or the query
budget. The bound concerns oracle queries; it gives no gate-time certificate.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverUC
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver GlobalLayout ReceiverDummy

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The combined adversary/environment public oracle budget on their actual
linked program. Hosting preserves the adversary's private state across calls. -/
abbrev PublicQueries (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) (Q : ℕ) : Prop :=
  OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) (jointProgram A Z κ z) Q

/-- Every public quantum adversary has one global simulator for all quantum
environments. A single coherent call on a superposition of SIDs counts once. -/
theorem exists_simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) :
    ∀ (A : Adv P Sid AQ AR LA), ∃ S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR),
    ∀ (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (E : Set Bool)
      (Q : ℕ) (c : ℝ), 0 < c → PublicQueries A Z κ z Q →
      |((qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (ReceiverReal.protocol sid encS)
          A {1} Z κ z).toOuterMeasure E).toReal -
        ((SetupPorts.exec (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
          S {1} Z κ z).toOuterMeasure E).toReal| ≤ Case.clippedReceiverBound H c Q Q := by
  intro A
  refine ⟨ReceiverDummyIdeal.simulator sid encS A,?_⟩
  intro Z κ z E Q c hc hQ
  rw [ReceiverDummyReal.execution_eq,ReceiverDummyIdeal.execution_eq]
  exact ReceiverGlobalBound.receiver_real_ideal sid encS keyS hS H hc (joint A Z) κ z E hQ

section QueryAccounting
omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Bound the native linked adversary and environment before introducing the
relay. The projection spends at most the same number of public evaluations. -/
theorem queries_of_linked (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost ReceiverDummyCost.shared)
      (((outer A κ).host (Z.Reg κ)).link (Z κ z)) Q) : PublicQueries A Z κ z Q :=
  ReceiverDummyCost.narrow_budget _ hq

/-- A direct caller allowance and a total allowance for the adversary's
activations can be supplied separately. No charge is made for the relay. -/
theorem queries_add (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) (k : AQ → ℕ) {QZ QA : ℕ}
    (ha : ∀ a s, OracleComp.IsCostBounded (portCost ReceiverDummyCost.shared)
      (((A κ {1}).handle a).run s) (k a))
    (hz : OracleComp.IsCostBounded (portCost ReceiverDummyCost.shared) (Z κ z) QZ)
    (hza : OracleComp.IsCostBounded (portCost (ReceiverDummyCost.activated k)) (Z κ z) QA) :
    PublicQueries A Z κ z (QZ + QA) := ReceiverDummyCost.joint_add A Z κ z k ha hz hza

end QueryAccounting

/-- Separate limits on each client's public evaluations, even when A keeps
state across activations. Erasing the proof-only caller tags recovers the
unchanged joint program. -/
theorem exists_simulator_by_caller (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P)
    (A : Adv P Sid AQ AR LA) :
    ∃ S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR),
    ∀ (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (E : Set Bool)
      (QA QZ : ℕ) (c : ℝ), 0 < c →
      OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .adversary)
        (ReceiverDummyCostsByCaller.track A Z κ z) QA →
      OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .environment)
        (ReceiverDummyCostsByCaller.track A Z κ z) QZ →
      |((qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (ReceiverReal.protocol sid encS)
          A {1} Z κ z).toOuterMeasure E).toReal -
        ((SetupPorts.exec (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
          S {1} Z κ z).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c (QA + QZ) (QA + QZ) := by
  obtain ⟨S,h⟩ := exists_simulator sid encS keyS hS H A
  exact ⟨S,fun Z κ z E QA QZ c hc ha hz =>
    h Z κ z E (QA + QZ) c hc (ReceiverDummyCostsByCaller.joint_add A Z κ z ha hz)⟩

end EchoOT.BatchOT.Global.ReceiverUC
