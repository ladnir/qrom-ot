import QromOT.Efficiency.Sampling.HonestCertificate
import QromOT.Efficiency.Sampling.Sampled

/-! # Instantiating the cached reduction controller -/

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

def passiveInitial (k : ℕ) : ProbComp (HonestPublicState (I.hide k)) :=
  (fun t => (.inl t, none)) <$> coins (I.enc k) (I.key k) (I.hide k)

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

def passiveBody (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) :=
  BodyPPT port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckHonest circuit k (I.hide k) (I.enc k) (I.key k) k (p.eval k))
    (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) ((Equiv.prodAssoc _ _ _).symm) (c k) (d k))
    (fun _ => Fin.valEmbedding)

theorem passive_of_body (samp : PrefixSampler c (passiveInitial I))
    (hn : port.UniformNormalization)
    (ha : ComputableInPolyTime (fun k => A (F k) Sid) encUnary encUnary)
    (hb : ComputableInPolyTime (fun k => B (F k)) encUnary encUnary)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (p : Polynomial ℕ) (step : passiveBody I D sid c d port circuit p) :
    Nonempty (passiveController I D sid port circuit p) := by
  have width : ComputableInPolyTime (fun k => A (F k) Sid + B (F k)) encUnary encUnary := by fun_prop
  refine ⟨sampledController port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckHonest circuit k (I.hide k) (I.enc k) (I.key k) k (p.eval k)) (fun _ => Fin.valEmbedding)
    (fun _ _ => (Equiv.prodAssoc _ _ _).symm) c d samp ?_ hn step ha hb hc hd
    (realJoint_lend F D sid width) (fun k => direct (writeCost (P := F k)))
    (realJoint_charge F D sid) ?_ ?_⟩
  · intro k x
    unfold drawEmpty passiveInitial
    rw [Functor.map_map]
    rfl
  · intro k x q m r hr
    exact honestClean_growth _ _ _ _ _ _ _ _ _ _ q m r hr
  · intro k x q m
    exact honestClean_elementary _ _ _ _ _ _ _ _ _ _ q m

end QromOT.BatchOT.Global.CertifiedProfile
