import QromOT.Efficiency.Realization.Default
import QromOT.Efficiency.Sender.Branch
import QromOT.Efficiency.Simulator.Sender.DecisionDrawRun
import QromOT.Efficiency.Simulator.Sender.DecisionDrawPPT
import QromOT.Efficiency.Simulator.Sender.DecisionSamplers

/-! The simulator's adaptive sender computation, including the freshness draws. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictDefault

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq Receiver.Rows AuthenticatedLayout CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort)
open SimQPTExplicit
open CertifiedStrictInitFamily (defaults)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, Codecs (F k)} {port : KeyReplyPort F}
  (r : ReductionFields I D sid port sidCode coords) (d : ScalarDefaults I D sid r)
  (a : PassiveQPTInit.ScalarAccuracy r.passive)

open CertifiedSenderControl Turing.MultiTapeTM

theorem draw_agrees
    (order : ∀ k, (I.cfg k).rows =
      (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm) :
    DrawExact D sid external r.tapes
      (fun k cap dig keys f =>
        senderDrawWord D sid external r.read r.alg r.crypt r.index r.seed.val k cap dig keys f)
      (defaults I D sid r) I.cfg :=
  fun j cap pos hp dig keys f =>
    senderDrawWord_exact D sid external r.read r.alg r.crypt r.index r.seed.val j pos cap hp
      (defaults I D sid r j) rfl rfl (I.cfg j) (order j) (I.valid j).solve dig keys f

theorem draw_efficient (full : ∀ k, Function.Surjective (D k).outSeed.enc) :
    DrawPPT D sid external (fun k cap dig keys f =>
        senderDrawWord D sid external r.read r.alg r.crypt r.index r.seed.val k cap dig keys f) := by
  let input := encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encBits)))
  have p := ComputableInPolyTime.id' (encIn := input)
  exact senderDrawWord_lift D sid external r.read r.alg r.crypt r.index r.sizes r.images r.localWidths
    r.seed.val r.seed.ppt (senderOutSeed_ppt r.sizes full) (senderRawBits_ppt r.sizes)
    (CertifiedFixedCodec.warmChoiceSampler_ppt r.sizes) (cap := fun x => x.2.1)
    p.fst' p.snd'.snd'.fst' p.snd'.snd'.snd'.fst' p.snd'.snd'.snd'.snd'

end QromOT.BatchOT.Global.CertifiedStrictDefault
