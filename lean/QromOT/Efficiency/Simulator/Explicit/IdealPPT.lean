import QromOT.Efficiency.Simulator.Explicit.SenderIdealWords

/-! # Strict bounded execution of the native simulator's readiness and write calls -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SimQPT CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} (pos : (x : X) → WirePos (ReceiverRuntime.W (F (k x)) Sid))
  {cap : X → ℕ} (hcap : ComputableInPolyTime cap i encUnary)

include hcap in
theorem receiver_readiness_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBool (fun x =>
      Receiver.Sim.ready (P := F (k x)) <$> lowerRuntime sid ((imported D sid external).atParam (k x))
        (importedLend D sid external (k x)) (pos x) (cap x)
        (ReceiverRuntime.callIdeal (Sid := Sid) (.inr .query))) :=
  (networkWord_ppt D sid external encBool _ _ _ (const [true,false,false,false])
    hcap (routedReady_ppt true)).of_eq (fun x =>
      (receiver_readiness_word D sid external (k x) (pos x) (cap x)).symm)

include hcap in
theorem sender_readiness_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBool (fun x =>
      Sender.SimS.recvReady (P := F (k x)) <$> lowerSender sid ((imported D sid external).atParam (k x))
        (importedLend D sid external (k x)) (pos x) (cap x)
        (SenderRuntime.callIdeal (Sid := Sid) (.inr .query))) :=
  (networkWord_ppt D sid external encBool _ _ _ (const [true,false,false,false])
    hcap (routedReady_ppt false)).of_eq (fun x =>
      (sender_readiness_word D sid external (k x) (pos x) (cap x)).symm)

include hcap in
theorem receiver_install_ppt (packet : (x : X) → (F (k x)).Packet)
    (digest : (x : X) → BitVec (F (k x)).wb)
    (haddr : ComputableInPolyTime (fun x => GlobalLayout.addressBits (F (k x)) Sid) i encUnary)
    (hans : ComputableInPolyTime (fun x => GlobalLayout.answerBits (F (k x))) i encUnary)
    (p : ComputableInPolyTime (fun x => word (packetCode (F (k x))) (packet x)) i encBits)
    (h : ComputableInPolyTime (fun x => word (digestCode (F (k x))) (digest x)) i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBool (fun x => lowerRuntime sid ((imported D sid external).atParam (k x))
      (importedLend D sid external (k x)) (pos x) (cap x)
      (ReceiverRuntime.install (Sid := Sid) (packet x,digest x))) :=
  (networkWord_ppt D sid external encBool _ _ _
    (bitsCons (const true) (bitsCons (const true)
      (bindingWriteWord_ppt sid packet digest haddr hans p h))) hcap routedInstall_ppt).of_eq fun x =>
        (receiver_install_word D sid external (k x) (pos x) (cap x) (packet x,digest x)).symm

include hcap in
theorem sender_install_ppt (K : (x : X) → (F (k x)).Flight1)
    (p : (x : X) → (F (k x)).Row → ZMod 2 → (F (k x)).Pad)
    (key : (x : X) → (F (k x)).Row → ZMod 2 → (F (k x)).Key)
    (w : ComputableInPolyTime (fun x => encList (entryEnc (F (k x)) sid) (AuthSender.write (K x) (p x) (key x)))
      i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBool (fun x => lowerSender sid ((imported D sid external).atParam (k x))
      (importedLend D sid external (k x)) (pos x) (cap x)
      (SenderRuntime.install (Sid := Sid) (.sender (K x) (p x) (key x)))) :=
  (networkWord_ppt D sid external encBool _ _ _
    (bitsCons (const true) (bitsCons (const true) w)) hcap routedInstall_ppt).of_eq fun x =>
      (sender_install_word D sid external (k x) (pos x) (cap x) (K x) (p x) (key x)).symm

end QromOT.BatchOT.Global.SimQPTExplicit
