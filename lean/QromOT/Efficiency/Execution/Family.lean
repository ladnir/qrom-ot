import QromOT.Efficiency.Execution.Profile
import QromOT.Efficiency.Sender.Advice
/-! # The real family, ideal family and uniform simulator in the global UC API -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.CertifiedProfile
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

structure Instances (F : ℕ → Params) where
  enc : ∀ k, ProbComp (F k).EncCoins
  key : ∀ k, ProbComp (F k).KeyCoins
  cfg : ∀ k, CorruptSender.SimConfig (F k)
  hide : ∀ k, Receiver.Rows.RowHiding (F k)
  bad : ℕ → ℝ
  valid : ∀ k, OTSecurity.Assumptions (enc k) (key k) (cfg k) (hide k) (bad k)
  out : ∀ k d, Nonempty ((F k).Out d)

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def real : Computational.Global.Family (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F) where
  reg k _ := ReceiverReal.Reg (F k) Sid
  protocol k := CertifiedReal.protocol sid (I.enc k) (I.key k)

def ideal : Computational.Global.Family (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (CertifiedNetworkIdeal.idealNetwork F) where
  reg _ _ := Empty
  protocol k := AuthenticatedForward.protocol (P := F k) sid

variable (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F))

def sim : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (CertifiedNetworkIdeal.idealNetwork F) :=
  fun k => CertifiedSimLowerController.simulator sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (A k)

omit [∀ k, Nonempty (F k).RowPub] in
theorem carry (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (h : (source F D sid (LA := LA) external).Tests A C Z) :
    (target F D sid (LA := LA) external).Tests (sim I D sid external A) C Z :=
  ⟨h.1, trivial⟩

/-- The clock is selected after the context and auxiliary inputs. The simulator
and all its interfaces have already been fixed. The clock is not given to it. -/
theorem run_bound (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hA : Computational.Global.liftQPT (source F D sid (LA := LA) external) A)
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
      (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (hZ : (source F D sid (LA := LA) external).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ a : QuantumAdvice, (CertifiedJointCost.fixed F sid (LA := LA) A C Z z).IsQPTWithAdvice
      (realJoint F D sid) (realPresentation F D sid).lend a.interleave ∧
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ k (c : ℝ) (h : FS.Seeded.Hashes (F k)) (foreign : ForeignSeed.Hashes (F k) Sid),
        0 < c →
        (Game.advantage
          (Computational.Global.run (CertifiedSetupWords.setup F sid)
            (real I D sid (LA := LA) external) A C Z k (z k))
          (Computational.Global.run (CertifiedSetupWords.setup F sid)
            (ideal D sid (LA := LA) external) (sim I D sid external A) C Z k (z k)) : ℝ) ≤
          AuthenticatedOT.seededBound sid (I.enc k) (I.key k) (I.hide k)
            (I.valid k).sound (I.bad k) c h foreign (A k) C (Z k) k (z k)
            (T k + T k * T k) (T k) := by
  obtain ⟨a,ha,T,hT,hb⟩ := joint_budget F D sid (LA := LA) external A C Z hw hcap control hA hZ z hz
  refine ⟨a,ha,T,hT,?_⟩
  intro k c h foreign hc
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact AuthenticatedOT.elementary_seeded_bound sid (I.enc k) (I.key k) (I.cfg k) (I.hide k)
    (I.valid k) (I.out k) (A k) C (Z k) k (z k) _ _ _ c h foreign hc (hb k).1 (hb k).2

end QromOT.BatchOT.Global.CertifiedProfile
