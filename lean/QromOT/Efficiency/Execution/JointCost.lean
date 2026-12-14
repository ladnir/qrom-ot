import QromOT.Efficiency.Network.Bounds
import QromOT.Efficiency.Execution.WordClock
import QromOT.Efficiency.Execution.ElementaryOT
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink

/-! # The joint caller's query, programming, and activation budgets -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedJointCost

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplayCaller
open AuthenticatedReceiver (RealAdv)
open CertifiedNetworkBounds

variable {Sid : Type} [Session Sid] (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (A : ∀ k, RealAdv (F k) sid (AQ k) (AR k) (LA k)) (C : Finset (Fin 2))
    (Z : ∀ k, ScopedCaller (F k) sid C (AQ k) (AR k) (LA k))

abbrev caller := DepQEnvironmentOn.diagonal (fun k => joint (A k) C (Z k))

def fixed (z : ℕ → List Bool) :=
  {caller F sid A C Z with init := fun k _ => (caller F sid A C Z).init k (z k)}

theorem budgets (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (hw : PolynomiallyBounded (replyCap F D))
    {adv : QuantumAdvice}
    (h : (fixed F sid A C Z z).IsQPTWithAdvice (realJoint F D sid) (realPresentation F D sid).lend adv) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ k,
      AuthenticatedOT.Queries sid C (A k) (Z k) k (z k) (T k) (T k * T k) ∧
      OracleComp.IsCostBounded (portCost CertifiedSender.localCalls)
        (joint (A k) C (Z k) k (z k)) (T k) := by
  obtain ⟨T,hT,hb⟩ := Computational.Global.port_budget_of_advice h hw
    (realReplyBound F D sid) z hz
  refine ⟨T,hT,fun k => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact (hb k (direct evalCost) 1 (by
      rintro (_ | ⟨_,_ | _⟩) _ <;> simp [direct, evalCost])).mono (Nat.mul_one _).le
  · refine hb k (direct writeCost) (T k) ?_
    rintro (_ | ⟨origin,req⟩) hq
    · exact Nat.zero_le _
    · have he := CertifiedSetupWords.writeCount_le_length (P := F k) sid (origin,req)
      cases req <;> exact he.trans hq
  · exact (hb k CertifiedSender.localCalls 1 (by
      rintro (_ | _) _ <;> simp [CertifiedSender.localCalls])).mono (Nat.mul_one _).le

end QromOT.BatchOT.Global.CertifiedJointCost
