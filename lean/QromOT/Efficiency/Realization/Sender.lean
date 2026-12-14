import QromOT.Efficiency.Realization.Default
import QromOT.Efficiency.Realization.SenderFirst
import QromOT.Efficiency.Realization.SenderDraw

/-! Assemble the adaptive calls with the stateful scheduler. -/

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

theorem sender (full : ∀ k, Function.Surjective (D k).outSeed.enc)
    (order : ∀ k, (I.cfg k).rows =
      (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm) :
    branchPPT I D sid r.tapes r.tail (defaults I D sid r)
      (draws I D sid r d a) (fallback I D sid r d) external {0} := by
  exact sender_branch I D sid r.tapes r.tail (defaults I D sid r) (draws I D sid r d a)
    (fallback I D sid r d) external (widths I D sid r)
    (CertifiedStrictInitFamily.simImages r.images r.tailCode.valid) r.sizes r.images
    (fun C => (fallbackWord I D sid r d C).ppt) r.read r.alg r.crypt r.localWidths (fun _ => rfl)
    _ _ (draw_efficient I D sid external r full) (first_efficient I D sid external r)
    (draw_agrees I D sid external r order) (first_agrees I D sid external r)

end QromOT.BatchOT.Global.CertifiedStrictDefault
