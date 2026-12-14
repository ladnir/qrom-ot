import QromOT.Efficiency.Execution.GlobalAbsorb
import QromOT.Efficiency.Execution.JointCost
import QromOT.Efficiency.Network.Widths
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-! # The all-participant global OT profiles and native caller costs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open AuthenticatedAbsorb (joint)

variable {Sid : Type} [Session Sid] (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev source : Computational.Global.Profile (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) (realNetwork F) :=
  Computational.Global.Profile.all (realRouted F D external)

abbrev target : Computational.Global.Profile (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) (CertifiedNetworkIdeal.idealNetwork F) :=
  Computational.Global.Profile.all (CertifiedNetworkIdeal.idealRouted F D sid external)

variable (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) (realNetwork F)) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)

theorem replyBound (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k) :
    ∃ b : Polynomial ℕ, ∀ k q r, ((Computational.Global.exports (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external)).reply k q r).length ≤
      b.eval k := by
  obtain ⟨b,hb⟩ := ((CertifiedNetworkWidths.replyCap_poly F D hw).add hcap).exists_polynomial_le
  refine ⟨b,fun k q r => le_trans ?_ (hb k).2⟩
  rcases q with (q|q)|q
  · exact (realReplyBound F D sid k (.inl (.inl q)) r).trans (Nat.le_add_right _ _)
  · exact (control k q r).trans (Nat.le_add_left _ _)
  · exact (realReplyBound F D sid k (.inr q) r).trans (Nat.le_add_right _ _)

/-- The same admissible state enters both seeded tests. The clock bounds
public evaluations and protocol activations separately. A list may contain
up to one entry per request bit, giving the quadratic allowance for entries. -/
theorem joint_budget (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hA : Computational.Global.liftQPT (source F D sid (LA := LA) external) A)
    (hZ : (source F D sid (LA := LA) external).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ a : QuantumAdvice, (CertifiedJointCost.fixed F sid (LA := LA) A C Z z).IsQPTWithAdvice
      (realJoint F D sid) (realPresentation F D sid).lend a.interleave ∧
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ k,
        AuthenticatedOT.Queries sid C (A k) (Z k) k (z k) (T k) (T k * T k) ∧
        OracleComp.IsCostBounded (portCost CertifiedSender.localCalls)
          (joint (A k) C (Z k) k (z k)) (T k) := by
  obtain ⟨b,hb⟩ := replyBound F D sid (LA := LA) external hw hcap control
  obtain ⟨a,ha⟩ := hZ.advised_absorption hA z
    (Computational.Global.cap_of_reply_polynomial A Z _ b hb)
  refine ⟨a,ha,?_⟩
  exact CertifiedJointCost.budgets F D sid (LA := LA) A C Z z hz
    (CertifiedNetworkWidths.replyCap_poly F D hw) (adv := a.interleave) ha

end QromOT.BatchOT.Global.CertifiedProfile
