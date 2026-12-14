import QromOT.Efficiency.Simulator.Explicit.ReceiverActivation
import QromOT.Efficiency.Simulator.Receiver.WordResult

/-! # Pack replies and updated state of the explicit receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open Turing.MultiTapeTM DepWordInterface
open SimQPT (imported exported importedLend exportedLend own lowerRuntime receiverResultCode
  receiverResultSplit receiverResultSplit_exact receiver_codec_cast receiver_routed_eq codec)
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)

theorem explicit_receiver_codec (k : ℕ) (s : ReceiverRuntime.Memory (F k)) :
    (explicitCodec I D sid T tail d draw fallback k {1}).enc (cast (receiver_state I sid d draw k).symm s) =
      word (SimQPT.receiverMemory (F k) (T k) (D k)) s := by
  exact receiver_codec_cast I D sid T tail draw fallback k s

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem explicit_receiver_result (k cap : ℕ)
    (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F k)) (hq : (exported D external).decodeQuery k req.1 req.2 = .inr q) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,{1}⟩ req s =
      let codec := explicitCodec I D sid T tail d draw fallback k {1}
      let se := receiver_state I sid d draw k
      let st := cast se (codec.decode s)
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      receiverResultSplit (realReply (F k) (D k)).width <$>
        (word (receiverResultCode (F k) (D k) (T k)) <$>
          lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
            pos cap (receiverSchedule (d k) sid (I.enc k) q st)) := by
  rw [explicit_receiver_step I D sid T tail d draw fallback external k cap req s q hq]
  dsimp only
  rw [Functor.map_map]
  congr 1
  funext r
  rw [show receiverResultSplit _ (word (receiverResultCode (F k) (D k) (T k)) r) = _ from
    receiverResultSplit_exact (D k) (T k) r, ← explicit_receiver_codec I D sid T tail d draw fallback k r.2]
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
