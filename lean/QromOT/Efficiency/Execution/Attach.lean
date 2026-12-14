import QromOT.Efficiency.Execution.Family
import QromOT.Efficiency.Execution.GlobalComp
import QromOT.Efficiency.Execution.AdversaryLift

/-! # Attaching the uniform global OT controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkBounds
open Turing.MultiTapeTM DepWordInterface


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))


abbrev controller := fun k => CertifiedSimLowerController.controller sid
  (I.enc k) (I.key k) (I.cfg k) (I.hide k)

abbrev ControllerCert :=
  DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess (controller I sid k)) k C)
    ((CertifiedNetworkIdeal.idealRouted F D sid (LA := LA) external).words.sum (CertifiedSetupWords.words F sid))
    (realRouted F D (LA := LA) external).words
    (lendSum (CertifiedNetworkIdeal.idealRouted F D sid (LA := LA) external).lend
      (CertifiedSetupWords.presentation F sid).lend) (realRouted F D (LA := LA) external).lend

theorem eligible (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F))
    (ha : (source F D sid (LA := LA) external).Eligible A)
    (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    (s : ControllerCert I D sid (LA := LA) external) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controller I sid p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target F D sid (LA := LA) external).Eligible (sim I D sid external A) := by
  obtain ⟨⟨a⟩,_⟩ := ha
  obtain ⟨b,hb⟩ := (CertifiedNetworkWidths.replyCap_poly F D hw).exists_polynomial_le
  refine ⟨⟨CertifiedGlobalComp.certificate (M := CertifiedNetworkIdeal.idealNetwork F) A
    (controller I sid) (realRouted F D external) (CertifiedNetworkIdeal.idealRouted F D sid external)
    a s (CertifiedSetupWords.uniformNormalization F sid valid)
    (CertifiedSetupWords.hasLendCard F sid width) b ?_ size hsize bounded⟩,trivial⟩
  intro k q r
  apply le_trans _ (hb k).2
  rcases q with q|q
  · exact realReplyBound F D sid k (.inl (.inr q)) r
  · exact realReplyBound F D sid k (.inr q) r

end QromOT.BatchOT.Global.CertifiedProfile
