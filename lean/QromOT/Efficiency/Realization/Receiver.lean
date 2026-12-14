import QromOT.Efficiency.Realization.Default
import QromOT.Efficiency.Simulator.Explicit.ReceiverCert

/-! Certify the deployed corrupt-receiver branch from the shared fields. -/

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
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, Codecs (F k)} {port : KeyReplyPort F}
  (r : ReductionFields I D sid port sidCode coords) (d : ScalarDefaults I D sid r)
  (a : PassiveQPTInit.ScalarAccuracy r.passive)

theorem receiver_branch :
    branchPPT I D sid r.tapes r.tail (defaults I D sid r)
      (draws I D sid r d a) (fallback I D sid r d) external {1} :=
  explicit_receiver_branch_ppt I D sid r.tapes r.tail (defaults I D sid r)
    (draws I D sid r d a) (fallback I D sid r d) external r.read r.alg r.crypt r.index
    (widths I D sid r) (CertifiedStrictInitFamily.simImages r.images r.tailCode.valid)
    (fun C => (fallbackWord I D sid r d C).ppt) r.sizes r.images r.localWidths
    (fun _ => rfl) r.seed.ppt

end QromOT.BatchOT.Global.CertifiedStrictDefault
