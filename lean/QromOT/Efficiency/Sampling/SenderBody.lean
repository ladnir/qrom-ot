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

def senderInitial (k : ℕ) : ProbComp (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)) :=
  (fun t => (t,t.initial)) <$> KeyMemory.Coins.sample (I.key k)

variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))

def senderBody (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) :=
  BodyPPT port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckSender circuit k (I.key k) k (p.eval k))
    (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (c k) (d k))
    (fun _ => Fin.valEmbedding)

theorem sender_of_body (samp : PrefixSampler c (senderInitial I))
    (hn : port.UniformNormalization)
    (ha : ComputableInPolyTime (fun k => A (F k) Sid) encUnary encUnary)
    (hb : ComputableInPolyTime (fun k => B (F k)) encUnary encUnary)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (p : Polynomial ℕ) (step : senderBody I D sid c d port circuit p) :
    Nonempty (senderController I D sid port circuit p) := by
  have width : ComputableInPolyTime (fun k => A (F k) Sid + B (F k)) encUnary encUnary := by fun_prop
  refine ⟨sampledController port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckSender circuit k (I.key k) k (p.eval k)) (fun _ => Fin.valEmbedding)
    (fun _ _ => Equiv.refl _) c d samp ?_ hn step ha hb hc hd
    (realJoint_lend F D sid width) (fun k => direct (writeCost (P := F k)))
    (realJoint_charge F D sid) ?_ ?_⟩
  · intro k x
    unfold drawEmpty senderInitial
    rw [Functor.map_map]
    rfl
  · intro k x q m r hr
    exact senderWith_growth _ _ _ _ _ _ q m r hr
  · intro k x q m
    exact senderWith_elementary _ _ _ _ _ _ q m

end QromOT.BatchOT.Global.CertifiedProfile
