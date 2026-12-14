import QromOT.Efficiency.Simulator.Explicit.Certificate

/-! # Target eligibility after attaching the explicit sampled controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedNetworkBounds AuthenticatedLayout
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def attached (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F)) :
    Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (CertifiedNetworkIdeal.idealNetwork F) :=
  fun k => AuthenticatedAbsorb.compSim (A k) (explicitSampledController I sid d draw k)

theorem explicit_sampled_eligible
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
    (ha : (source F D sid (LA := LA) external).Eligible A)
    (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    (s : ExplicitCert I D sid d draw external) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : (explicitMachine I sid d draw p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target F D sid (LA := LA) external).Eligible (attached I D sid d draw external A) := by
  obtain ⟨⟨a⟩,_⟩ := ha
  obtain ⟨b,hb⟩ := (CertifiedNetworkWidths.replyCap_poly F D hw).exists_polynomial_le
  refine ⟨⟨CertifiedGlobalComp.certificate (M := CertifiedNetworkIdeal.idealNetwork F) A
    (explicitSampledController I sid d draw) (realRouted F D external) (CertifiedNetworkIdeal.idealRouted F D sid external)
    a s (CertifiedSetupWords.uniformNormalization F sid valid)
    (CertifiedSetupWords.hasLendCard F sid width) b ?_ size hsize bounded⟩,trivial⟩
  intro k q r
  apply le_trans _ (hb k).2
  rcases q with q|q
  · exact realReplyBound F D sid k (.inl (.inr q)) r
  · exact realReplyBound F D sid k (.inr q) r

end QromOT.BatchOT.Global.SimQPTExplicit
