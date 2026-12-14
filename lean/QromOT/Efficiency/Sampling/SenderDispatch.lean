import QromOT.Efficiency.Sampling.SenderParty

/-! # Dispatch the sender test on the actual four control channels -/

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
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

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

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
    {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {st msg : X → List Bool}

open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords

open CertifiedFixedCodec HonestQPTFrame CertifiedRows
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]

abbrev TestInput := PPTParam 0 × (((Unit ⊕ Unit) ⊕ Bool) × List Bool) × List Bool
def testEnc : TestInput ↪ List Bool :=
  encHandlerCall (encPPTParam 0) (encFinite _) encBits

def senderStep (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (tag : (Unit ⊕ Unit) ⊕ Bool) (x : TestInput) :=
  rawStep port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckSender circuit k (I.key k) k (p.eval k))
    (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (c k) (d k))
    (fun _ => Fin.valEmbedding) x.1 (tag,x.2.1.2) x.2.2

theorem senderBody_dispatch
    (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (g : HonestQPTField.Crypto F D T)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (p : Polynomial ℕ)
    (hnet : IsOraclePPTOn testEnc (encProd encBits encBits)
      (senderStep I D sid (senderCode D T) d port circuit p (.inl (.inr ())))) :
    senderBody I D sid (senderCode D T) d port circuit p := by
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
    (branch := senderStep I D sid (senderCode D T) d port circuit p)
    (by unfold testEnc encHandlerCall; fun_prop) ?_
  have hc := (uniform_senderPrefix t v).valid
  rintro ((⟨⟩ | ⟨⟩) | (_ | _))
  · exact (senderParty_ppt D sid d T u t v hd hk ht hm).isOraclePPTOn.of_eq
      (fun x => (senderParty_eq I D sid d T port circuit p x.1 x.2.2 x.2.1.2).symm)
  · exact hnet
  · exact senderEval_ppt I D sid (senderCode D T) d port circuit p Prod.fst u hc hd hk ht
      (senderDescriptor_fields D sid d u w t v a g hd hk ht) (fun x => x.2.1.2)
  · exact (senderProgram_ppt sid (senderCode D T) d port u hc hd hk ht hm).isOraclePPTOn.of_eq
      (fun x => (senderProgram_eq I D sid (senderCode D T) d port circuit p x.1 x.2.2 x.2.1.2).symm)

end QromOT.BatchOT.Global.CertifiedProfile
