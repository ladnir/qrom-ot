import QromOT.Efficiency.Realization.Default
import QromOT.Efficiency.Sender.Branch
import QromOT.Efficiency.Simulator.Sender.DecisionFirstRun
import QromOT.Efficiency.Simulator.Sender.DecisionFirstPPT

/-! The authenticated simulator's first response on the deployed ports. -/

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

theorem first_agrees : FirstExact D sid external r.tapes
    (senderFirstWord D sid external r.read r.crypt r.writes) (defaults I D sid r) :=
  fun j cap pos hp m => senderFirstWord_exact D sid external r.read r.crypt r.writes j pos cap hp
    (defaults I D sid r j) rfl m

theorem first_efficient : FirstPPT D sid external
    (senderFirstWord D sid external r.read r.crypt r.writes) := by
  let input := encProd encUnary (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
  have p := ComputableInPolyTime.id' (encIn := input)
  exact senderFirstWord_lift D sid external r.read r.crypt r.writes r.sizes r.localWidths
    p.fst' p.snd'.fst' p.snd'.snd'.fst' p.snd'.snd'.snd'.fst'
    p.snd'.snd'.snd'.snd'.fst' p.snd'.snd'.snd'.snd'.snd'

end QromOT.BatchOT.Global.CertifiedStrictDefault
