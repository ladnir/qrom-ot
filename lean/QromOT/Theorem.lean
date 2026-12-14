import QromOT.Regev.GlobalSecurity

/-! # Global OT on a concrete environment–adversary interface

Requests are arbitrary classical words. Each call also lends k+1 qubits
and returns k+1 classical bits. Longer replies can use repeated calls.
The general theorem in QromOT.Regev.GlobalSecurity allows any polynomial reply capacity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevInstance

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM DepWordInterface
open FS.Growing CertifiedProfile RegevSample

abbrev Request (_ : ℕ) := List Bool
abbrev Reply (k : ℕ) := BitString (n k)
abbrev ControlLend (k _ : ℕ) (_ : Request k) := Fin (n k)

def controlWords : DepWordInterface (fun k => netSpec (Request k) (Reply k)) where
  Channel := Unit
  channel _ _ := ()
  request _ := id
  decodeQuery _ _ := id
  decodeQuery_request _ _ := rfl
  reply k _ := CertifiedSetupWords.wireWord (n k)
  decodeReply k _ := BitString.ofList (n k)
  decodeReply_reply _ _ _ := BitString.ofList_ofFn _
  replyNormalize k _ w := List.ofFn (BitString.ofList (n k) w)
  reply_decodeReply _ _ _ := rfl
  computable_replyNormalize k := RegevGates.normalize_ppt
    (ComputableInPolyTime.const (n k)) (ComputableInPolyTime.snd _ _)
  requestNormalize _ _ := id
  request_decodeQuery _ _ _ := ⟨rfl,rfl⟩
  computable_requestNormalize _ := ComputableInPolyTime.snd _ _

def control : Presentation (fun k => ControlLend k k)
    (fun k => netSpec (Request k) (Reply k)) where
  words := controlWords
  card k _ := n k
  lend _ _ := Equiv.refl _

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)

/-- The batch contains k+1 chosen transfers of k+1-bit messages.
The setup is shared, with authenticated forwarding in the ideal world.
Both profiles are unrestricted beyond CSLib's native efficiency conditions. -/
theorem _root_.QromOT.regev_realizes_ot
    (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((explicitReal D sid (LA := ControlLend) control (data sid)).protocol k) k C)
      (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
      (CertifiedSetupWords.presentation F sid).lend HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := ControlLend) control) (target F D sid (LA := ControlLend) control)
      (explicitReal D sid (LA := ControlLend) control (data sid))
      (ideal D sid (LA := ControlLend) control) :=
  gaussian_global_ot sid (LA := ControlLend) control n_ppt.polynomiallyBounded
    (fun _ _ _ => le_of_eq List.length_ofFn) hard

end QromOT.BatchOT.Global.RegevInstance
