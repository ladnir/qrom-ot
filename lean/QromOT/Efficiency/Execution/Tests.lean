import QromOT.Efficiency.Execution.Attach
import QromOT.Efficiency.Execution.TapeReader
import QromOT.Efficiency.Oracle.Hash.NativeBank

/-! # Separation of the analytic, implementation and decision-LWE obligations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]


structure Rates (I : Instances F) where
  clip : ℕ → ℝ
  pos : ∀ k, 0 < clip k
  slack : (ℕ → ℕ) → ℕ → NNReal
  small : ∀ b, PolynomiallyBounded b → Negligible (slack b)
  honest : ∀ (b : ℕ → ℕ) k, Passive.εP (F k) (I.valid k).sound (I.hide k) (b k) (b k) ≤ (slack b k : ℝ)
  sender : ∀ (b : ℕ → ℕ) k, OTSecurity.senderLoss (b k) (I.bad k) + OTSecurity.firstLoss (F k) (b k) ≤ (slack b k : ℝ)
  receiver : ∀ (b : ℕ → ℕ) k, Receiver.Case.clippedReceiverBound (I.hide k) (clip k) (b k) (b k) ≤
    (slack b k : ℝ)

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))

abbrev ReaderAt (k : ℕ) := CertifiedSender.Reader (F k)

variable (coords : ∀ k, Codecs (F k)) {s : ℕ} (sidCode : Sid ↪ BitString s)

def passiveTest (Z : Computational.Global.Tester (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) ∅) (b : ℕ → ℕ) (k : ℕ) : ReaderAt (F := F) k :=
  CertifiedHonest.fullySeededKeyTest sid (I.enc k) (I.key k) (I.hide k) (QromOT.BatchOT.CertifiedHash.target (coords k))
    (foreign sidCode (coords k)) (A k) (Z k) (fun _ => b k)

def senderTest (Z : Computational.Global.Tester (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) {0}) (b N : ℕ → ℕ) (k : ℕ) : ReaderAt (F := F) k :=
  CertifiedSender.seededTest sid (I.key k) (QromOT.BatchOT.CertifiedHash.target (coords k)) (foreign sidCode (coords k))
    (CertifiedSender.activation (F k) * (4 * (b k + N k))) (b k) (A k) (Z k)


/-- These are budgets of the actual linked caller. In particular a local
delivery that issues no public query can still trigger private reads. -/
structure Caller (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (z : ℕ → List Bool) (Q W N : ℕ → ℕ) : Prop where
  efficient : ∃ a : QuantumAdvice, (CertifiedJointCost.fixed F sid (LA := LA) A C Z z).IsQPTWithAdvice
    (realJoint F D sid) (realPresentation F D sid).lend a.interleave
  aux : PolynomiallyBounded fun k => (z k).length
  publicReads : PolynomiallyBounded Q
  entries : PolynomiallyBounded W
  activations : PolynomiallyBounded N
  budget : ∀ k, AuthenticatedOT.Queries sid C (A k) (Z k) k (z k) (Q k) (W k)
  calls : ∀ k, OracleComp.IsCostBounded (portCost CertifiedSender.localCalls)
    (AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (N k)

/-- Only key tests need to run as stand-alone algorithms. The single input is
decoded by the same row format in both cases. -/
structure Tests (port : KeyReplyPort F) : Prop where
  passive : ∀ Z z Q W N, Caller D sid (LA := LA) external A ∅ Z z Q W N →
    Nonempty (Implementation port (passiveTest I D sid (LA := LA) external A coords sidCode Z
      (Q + W)) z)
  sender : ∀ Z z Q W N, Caller D sid (LA := LA) external A {0} Z z Q W N →
    Nonempty (Implementation port (senderTest I D sid (LA := LA) external A coords sidCode Z
      (Q + W) N) z)

end QromOT.BatchOT.Global.CertifiedProfile
