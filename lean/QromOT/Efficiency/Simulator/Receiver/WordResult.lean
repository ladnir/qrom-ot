import QromOT.Efficiency.Simulator.Receiver.DispatchNative
import QromOT.Efficiency.Simulator.SparseActivation

/-! # Pack the actual deployed receiver schedule result and next state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTState (TapeFields)

def receiverResultCode (P : Params) (D : Fields P) (T : TapeFields P) :
    BitCode (ReceiverResult P) :=
  (realReply P D).prod (receiverMemory P T D)

def receiverResultSplit (width : ℕ) (w : List Bool) : List Bool × List Bool :=
  (true :: w.take width,w.drop width)

theorem receiverResultSplit_exact {P : Params} (D : Fields P) (T : TapeFields P) (r : ReceiverResult P) :
    receiverResultSplit (realReply P D).width (word (receiverResultCode P D T) r) =
      (true :: word (realReply P D) r.1,word (receiverMemory P T D) r.2) := by
  rw [receiverResultSplit,receiverResultCode,word_prod,← length_word (realReply P D) r.1]
  simp

theorem receiverResultSplit_ppt {α : Type} {i : α ↪ List Bool} {width : α → ℕ}
    (hw : ComputableInPolyTime width i encUnary) :
    ComputableInPolyTime (fun x : α × List Bool => receiverResultSplit (width x.1) x.2)
      (encProd i encBits) (encProd encBits encBits) := by
  have hh := hw.comp (fst i encBits)
  exact (bitsCons (const true) (bitsTakeWithInput (snd i encBits) hh)).prod
    (bitsDropWithInput (snd i encBits) hh)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem receiver_word_result (k cap : ℕ) (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F k))
    (hq : (exported D external).decodeQuery k req.1 req.2 = .inr q) :
    Step I D sid T tail draw fallback external ⟨k,cap,{1}⟩ req s =
      let se : (machine I sid draw k {1}).State = ReceiverRuntime.Memory (F k) :=
        congrArg QMachine.State (receiver_routed_eq I sid k)
      let st := cast se ((codec I D sid T tail draw fallback k {1}).decode s)
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      receiverResultSplit (realReply (F k) (D k)).width <$>
        (word (receiverResultCode (F k) (D k) (T k)) <$>
          lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
            pos cap (sourceSchedule sid (I.enc k) q st)) := by
  rw [receiver_word_source I D sid T tail draw fallback external ⟨k,cap,{1}⟩ rfl req s q hq]
  dsimp only
  rw [Functor.map_map]
  congr 1
  funext r
  rw [show receiverResultSplit _ (word (receiverResultCode (F k) (D k) (T k)) r) =
    (true :: word (realReply (F k) (D k)) r.1,word (receiverMemory (F k) (T k) (D k)) r.2) from
      receiverResultSplit_exact (D k) (T k) r]
  rw [← receiver_codec_cast I D sid T tail draw fallback k r.2]
  rfl

end QromOT.BatchOT.Global.SimQPT
