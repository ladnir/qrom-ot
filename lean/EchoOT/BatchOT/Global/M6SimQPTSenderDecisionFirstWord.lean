import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionFirstWrite
import EchoOT.BatchOT.Global.M6PassiveQPTFresh
import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderFirstResult

/-! The first-flight word controller, including failed installation and the subsequent digest. -/
noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact BasisGates M6NetworkCodecs M6NetworkPorts M6SimQPT M6Rows
open M6HonestQPTField (Crypto Word)
open M6HonestQPTReadWord M6HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

def senderFirstFinish (k : ℕ) (nonce keys inbox flight digest : Word) : Word :=
  let m := M6HonestQPTFrame.tag [true] (M6HonestQPTFrame.tag [false,false] flight (message (F k) (D k)).width)
    (realReply (F k) (D k)).width
  m ++ nonce ++ keys ++ M6HonestQPTFrame.tag [true,false] digest (senderStage (F k)).width ++ inbox ++ m

def senderFirstWord (R : ReadFields F sid) (B : Crypto F D T) (W : WriteFields F D)
    (k cap : ℕ) (nonce keys inbox memory : Word) := do
  let t ← senderReadBatch sid R (M6PassiveQPT.fetchMain D sid external) k (senderKeyAddresses (F := F) sid k) []
  let outKeys := senderKeyWords sid R B k keys t
  let ok ← networkWord D sid external (true :: true :: firstInstallWord sid W k nonce outKeys) cap routedInstall
  if ok then
    let flight := M6PassiveQPT.firstKeys (F k) nonce
    let digest ← M6PassiveQPT.digestRead D sid external k .first flight
    pure (senderFirstFinish D k nonce keys inbox flight digest)
  else pure (List.replicate (realReply (F k) (D k)).width false ++ memory)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
