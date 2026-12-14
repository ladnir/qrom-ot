import QromOT.Efficiency.Sampling.PassiveSetup

/-! # Assembling the four channels of the passive controller -/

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
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid)

open CertifiedFixed FS AuthReceiverReplay CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

theorem passiveBody_dispatch (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ)
    (u : PublicWords sidCode coords sid)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hr : IsPPTOn testEnc prepEnc (fun x => passiveReady I sid c d port sidCode coords
      x.1.secParam x.2.2))
    (hp : IsOraclePPTOn testEnc (encProd encBits encBits) (fun x =>
      passiveStep I D sid c d port circuit p x.1 (.inl (.inl ())) x.2.2 x.2.1.2))
    (hn : IsOraclePPTOn testEnc (encProd encBits encBits) (fun x =>
      passiveStep I D sid c d port circuit p x.1 (.inl (.inr ())) x.2.2 x.2.1.2)) :
    passiveBody I D sid c d port circuit p := by
  have hk : ComputableInPolyTime (fun x : TestInput => x.1.secParam) testEnc encUnary := by
    unfold testEnc encHandlerCall
    fun_prop
  have ht : ComputableInPolyTime (fun x : TestInput => x.2.2) testEnc encBits := by
    unfold testEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : TestInput => x.2.1.2) testEnc encBits := by
    unfold testEnc encHandlerCall
    fun_prop
  refine IsOraclePPTOn.finite_cases (input := testEnc) (tagEncoding := encFinite _)
    (tag := fun x : TestInput => x.2.1.1)
    (branch := fun tag x => passiveStep I D sid c d port circuit p x.1 tag x.2.2 x.2.1.2)
    (by unfold testEnc encHandlerCall; fun_prop) ?_
  rintro ((⟨⟩ | ⟨⟩) | tag)
  · exact hp
  · exact hn
  · exact passiveGlobal_ppt I D sid c d port circuit p Prod.fst u hc hd hk ht hm hr tag

end QromOT.BatchOT.Global.CertifiedProfile
