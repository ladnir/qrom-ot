import QromOT.Efficiency.Simulator.Explicit.OtherHandle
import QromOT.Efficiency.Simulator.IdealStage

/-! # Uniform totalization of native ideal readiness and programming replies -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Sim SimQPT CertifiedNetworkIdeal CertifiedNetworkPorts CertifiedNetworkCodecs
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def routedReady (sender : Bool) (raw : List Bool) : Bool :=
  raw.headD false && !raw.tail.headD false &&
    readiness sender (readWord backdoorReply .ack raw.tail.tail)

theorem routedReady_ppt (sender : Bool) : ComputableInPolyTime (routedReady sender) encBits encBool :=
  let head : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := headD false
  let rest : ComputableInPolyTime (@List.tail Bool) encBits encBits := tail (encA := encBool)
  bool_and.comp ((bool_and.comp (head.prod (bool_not.comp (head.comp rest)))).prod
    ((decoded_readiness_ppt sender).comp (rest.comp rest)))

theorem routedReady_exact (sender : Bool) (k : ℕ) (raw : List Bool) :
    routedReady sender raw =
      (if sender then Receiver.Sim.ready else Sender.SimS.recvReady)
        (idealDecode (P := F k) (((imported D sid external).atParam k).decodeReply
          (idealQuery (Sid := Sid) (P := F k) (.inr .query)) raw)) := by
  cases raw with
  | nil => cases sender <;> rfl
  | cons a xs =>
    cases a
    · cases sender <;> rfl
    · cases xs with
      | nil => cases sender <;> rfl
      | cons b ys =>
        cases b
        · change readiness sender (readWord backdoorReply .ack ys) =
            (if sender then Receiver.Sim.ready else Sender.SimS.recvReady)
              (.inr (readWord backdoorReply .ack ys))
          cases readWord backdoorReply .ack ys <;> cases sender <;> rfl
        · cases sender <;> rfl

def routedInstall (raw : List Bool) : Bool :=
  raw.headD false && raw.tail.headD false && readWord BitCode.bool false raw.tail.tail

theorem routedInstall_ppt : ComputableInPolyTime routedInstall encBits encBool := by
  let head : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := headD false
  let rest : ComputableInPolyTime (@List.tail Bool) encBits encBits := tail (encA := encBool)
  have hd : ComputableInPolyTime (readWord BitCode.bool false) encBits encBool := by
    exact ((decoder BitCode.bool false).computableInPolyTime).of_enc_eq
      (encD := encBool) (fun b => by
        change encBool (readWord BitCode.bool false b) = word BitCode.bool (readWord BitCode.bool false b)
        cases readWord BitCode.bool false b <;> rfl)
  exact bool_and.comp ((bool_and.comp (head.prod (head.comp rest))).prod (hd.comp (rest.comp rest)))

theorem routedInstall_exact (k : ℕ) (p : ReceiverWrite.RequestWrite (F k)) (raw : List Bool) :
    routedInstall raw =
      installDecode (P := F k) (((imported D sid external).atParam k).decodeReply
        (installQuery (Sid := Sid) p) raw) := by
  cases raw with
  | nil => rfl
  | cons a xs =>
    cases a
    · rfl
    · cases xs with
      | nil => rfl
      | cons b ys => cases b <;> rfl

end QromOT.BatchOT.Global.SimQPTExplicit
