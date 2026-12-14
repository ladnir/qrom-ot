import QromOT.Efficiency.Execution.Tests

/-! # Computational global OT from implementations of the two vector tests -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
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



variable [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).Key]
variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))


variable (coords : ∀ k, Codecs (F k)) {s : ℕ} (sidCode : Sid ↪ BitString s)
    {n m w : ℕ → ℕ} {port : KeyReplyPort F} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I)

include rates law hard in
theorem close_at_input
    (tests : Tests I D sid (LA := LA) external A coords sidCode port)
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
      (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A C Z z Q W N) :
    Negligible (fun k => Game.advantage
      (Computational.Global.run (CertifiedSetupWords.setup F sid)
        (real I D sid (LA := LA) external) A C Z k (z k))
      (Computational.Global.run (CertifiedSetupWords.setup F sid)
        (ideal D sid (LA := LA) external) (sim I D sid external A) C Z k (z k))) := by
  have h := rates.small (Q + W) (caller.publicReads.add caller.entries)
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
    apply negligible_of_le ((reader.key_bound format I.key noise law hard).add h)
    intro k
    have hb := bound k
    simp only [AuthenticatedOT.seededBound, dite_true] at hb
    exact NNReal.coe_le_coe.mp (hb.trans (add_le_add le_rfl (rates.honest _ k)))
  by_cases hs : C = {0}
  · subst C
    obtain ⟨reader⟩ := tests.sender Z z Q W N caller
    apply negligible_of_le ((reader.key_bound format I.key noise law hard).add h)
    intro k
    have hb := bound k
    simp only [AuthenticatedOT.seededBound, dite_eq_right hp, dite_true, add_assoc] at hb
    exact NNReal.coe_le_coe.mp (hb.trans (add_le_add le_rfl (rates.sender _ k)))
  apply negligible_of_le h
  intro k
  have hb := bound k
  simp only [AuthenticatedOT.seededBound, dite_eq_right hp, dite_eq_right hs] at hb
  apply NNReal.coe_le_coe.mp
  by_cases hr : C = {1}
  · rw [ite_eq_left hr] at hb
    exact hb.trans (rates.receiver _ k)
  rw [ite_eq_right hr] at hb
  exact hb.trans (NNReal.coe_nonneg _)

include rates law hard in
/-- Conditional assembly. Simulator eligibility is derived by composing the
admitted adversary with a bounded controller. The two test implementations
are required only on the respective linked callers. The analytic rates do
not contain a computational distinguishing term. -/
theorem emulates_of_implementations
    (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    (count : CertifiedPartyUniform.Count F)
    (messageWidth : CertifiedPartyUniform.MessageWidth F D)
    (messageValid : CertifiedPartyUniform.MessageValidation F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (cert : ControllerCert I D sid (LA := LA) external) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controller I sid p.secParam)) p.secParam p.corrupted).State),
      ((cert.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (tests : ∀ A, (source F D sid (LA := LA) external).Eligible A →
      Tests I D sid (LA := LA) external A coords sidCode port) :
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (real I D sid (LA := LA) external) (ideal D sid (LA := LA) external) := by
  intro A ha
  refine ⟨sim I D sid external A, eligible I D sid external A ha hw valid width cert size hsize bounded,
    carry I D sid external A, ?_⟩
  intro C Z hZ z hz
  have hA := CertifiedAdversaryLift.liftQPT_of_fields F D sid (LA := LA) external ha count
    messageWidth messageValid valid width
  obtain ⟨a,had,T,hT,hb⟩ := joint_budget F D sid (LA := LA) external A C Z hw hcap control hA hZ z hz
  exact close_at_input I D sid (LA := LA) external A coords sidCode format noise law hard rates
    (tests A ha) C Z z T (fun k => T k * T k) T
    ⟨⟨a,had⟩,hz,hT,hT.mul hT,hT,fun k => (hb k).1,fun k => (hb k).2⟩

end QromOT.BatchOT.Global.CertifiedProfile
