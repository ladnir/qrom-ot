import QromOT.Efficiency.Execution.MatrixLedger
import QromOT.Efficiency.Execution.ExplicitEmulates

/-! # Per-environment quantitative bound for strict authenticated OT

Public reads, programmed entries, and schedule activations are separate.
The seeded reductions have a further internal read budget and the closed
algorithm has its own strict QPT certificate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM DepWordInterface Cslib.Probability
open CertifiedResample


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]



variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
open SimQPTExplicit
open HonestQPTFamily (Data)
variable (d : ∀ k, SimQPTExplicit.Defaults (F k)) (draw : Samplers I sid)


variable (B : Data F)

variable [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]
variable (coords : ∀ k, Codecs (F k)) {s : ℕ} (sidCode : Sid ↪ BitString s)
    {n m w : ℕ → ℕ} {port : KeyReplyPort F} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (rates : Rates I)

/-- No LWE charge under receiver corruption. Otherwise the witness is one
fixed QPT algorithm with input-independent advice and a uniform approximation
error for the two distributions. -/
inductive MatrixCharge (C : Finset (Fin 2)) (F : ℕ → Params) (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : (ℕ → NNReal) → Prop
  | zero (corrupt : C ≠ ∅ ∧ C ≠ {0}) : MatrixCharge C F n m w noise (fun _ => 0)
  | test (a : QuantumAdvice) (T : ℕ → List Bool → Game) (aux : ℕ → List Bool)
      (ε : ℕ → NNReal) (ht : IsQPTWithAdvice a encBool T)
      (ha : PolynomiallyBounded (fun k => (aux k).length)) (he : Negligible ε) :
      MatrixCharge C F n m w noise (fun k =>
        Fintype.card (F k).Row * Game.advantage
          ((LWE.realEnsemble n m w noise k).bind fun x => T k (encProd encBits encBits (aux k,x)))
          ((LWE.uniformEnsemble n m w k).bind fun x => T k (encProd encBits encBits (aux k,x))) +
        ε k + ε k)

include rates law in
theorem input_ledger (b : Tapes I B)
    (tests : Tests I D sid (LA := LA) external A coords sidCode port)
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
      (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A C Z z Q W N) :
    ∃ loss, MatrixCharge C F n m w noise loss ∧
      ∀ k, Game.advantage
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (explicitReal D sid (LA := LA) external B) A C Z k (z k))
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (ideal D sid (LA := LA) external) (attached I D sid d draw external A) C Z k (z k)) ≤
      b.εS k + b.εR k + (loss k + rates.slack (Q + W) k) + draw.simError k := by
  suffices mid : ∃ loss, MatrixCharge C F n m w noise loss ∧
      ∀ k, Game.advantage
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (real I D sid (LA := LA) external) A C Z k (z k))
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (ideal D sid (LA := LA) external) (sim I D sid external A) C Z k (z k)) ≤
      loss k + rates.slack (Q + W) k by
    obtain ⟨loss,charge,h⟩ := mid
    refine ⟨loss,charge,fun k => ?_⟩
    have hr := explicit_real_error I D sid (LA := LA) external A B b C Z k (z k)
    rw [Game.advantage_comm] at hr
    have hi := explicit_ideal_error I D sid (LA := LA) external A d draw C Z k (z k)
    exact (Game.advantage_triangle _ _ _).trans
      (add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add hr (h k))) hi)
  have bound (k : ℕ) :
      (Game.advantage
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (real I D sid (LA := LA) external) A C Z k (z k))
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (ideal D sid (LA := LA) external) (sim I D sid external A) C Z k (z k)) : ℝ) ≤
      AuthenticatedOT.seededBound sid (I.enc k) (I.key k) (I.hide k)
        (I.valid k).sound (I.bad k) (rates.clip k) (QromOT.BatchOT.CertifiedHash.target (coords k))
        (foreign sidCode (coords k)) (A k) C (Z k) k (z k) ((Q + W) k) (N k) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    exact AuthenticatedOT.elementary_seeded_bound sid (I.enc k) (I.key k) (I.cfg k) (I.hide k)
      (I.valid k) (I.out k) (A k) C (Z k) k (z k) _ _ _ _ _ _ (rates.pos k)
      (caller.budget k) (caller.calls k)
  by_cases hp : C = ∅
  · subst C
    obtain ⟨reader⟩ := tests.passive Z z Q W N caller
    obtain ⟨T,aux,ht,ha,hl⟩ := reader.oneMatrix format I.key noise law
    refine ⟨_,.test reader.advice T aux reader.error ht ha reader.negligible,fun k => ?_⟩
    refine le_trans ?_ (add_le_add (hl k) le_rfl)
    have hb := bound k
    simp only [AuthenticatedOT.seededBound, dite_true] at hb
    exact NNReal.coe_le_coe.mp (hb.trans (add_le_add le_rfl (rates.honest _ k)))
  by_cases hs : C = {0}
  · subst C
    obtain ⟨reader⟩ := tests.sender Z z Q W N caller
    obtain ⟨T,aux,ht,ha,hl⟩ := reader.oneMatrix format I.key noise law
    refine ⟨_,.test reader.advice T aux reader.error ht ha reader.negligible,fun k => ?_⟩
    refine le_trans ?_ (add_le_add (hl k) le_rfl)
    have hb := bound k
    simp only [AuthenticatedOT.seededBound, dite_eq_right hp, dite_true, add_assoc] at hb
    exact NNReal.coe_le_coe.mp (hb.trans (add_le_add le_rfl (rates.sender _ k)))
  refine ⟨_,.zero ⟨hp,hs⟩,fun k => ?_⟩
  rw [zero_add]
  have hb := bound k
  simp only [AuthenticatedOT.seededBound, dite_eq_right hp, dite_eq_right hs] at hb
  apply NNReal.coe_le_coe.mp
  by_cases hr : C = {1}
  · rw [ite_eq_left hr] at hb
    exact hb.trans (rates.receiver _ k)
  rw [ite_eq_right hr] at hb
  exact hb.trans (NNReal.coe_nonneg _)

end QromOT.BatchOT.Global.CertifiedProfile
