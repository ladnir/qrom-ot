import QromOT.Regev.GlobalSecurity
import QromOT.IdealBatchOT
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalRealization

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

end QromOT.BatchOT.Global.RegevInstance

namespace QromOT

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.Quantum.Computational.Global renaming Realizes → QuantumUC.Realizes
open BatchOTq (BatchInput)
open BatchOT.Global BatchOT.FS.Growing
open CertifiedNetworkPorts CertifiedProfile RegevInstance RegevSample

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)

/-- Decision LWE with uniform secret, independent discrete Gaussian errors
and polynomial classical and quantum advice independent of the challenge. -/
abbrev GaussianLWE := QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise

/-- One shared quantum random oracle. The session identifier determines the
reserved programming position. Public queries may span sessions. -/
abbrev GQRO := CertifiedSetupWords.setup F sid

/-- Arbitrary classical requests, with k+1 lent qubits and k+1 reply bits per call. -/
abbrev controlPorts := boundary F D (LA := ControlLend) RegevInstance.control

/-- The four-round protocol with its native and corruption-routed interfaces. -/
def RegevOT : Computational.Global.Endpoint (CertifiedSetupWords.deployment F sid) controlPorts
    (realNetwork F) where
  family := explicitReal D sid (LA := ControlLend) RegevInstance.control (data sid)
  network := realPort F D
  routedWords := (realRouted F D (LA := ControlLend) RegevInstance.control).words

/-- At parameter k, offer k+1 pairs of (k+1)-bit messages. -/
abbrev IdealBatchOT (k : ℕ) := BatchOTq.IdealBatchOT.ideal (F k)

/-- Forward the simulator's programming requests under the functionality's
authenticated session identity. The OT methods and state are unchanged. -/
def withProgramming
    (T : ∀ k, IdealFunctionality 2 (BatchInput (F k)) (OTOutput (F k).Output)
      OTBackdoor OTBackdoorReply) :
    Computational.Global.Endpoint (CertifiedSetupWords.deployment F sid) controlPorts
      (CertifiedNetworkIdeal.idealNetwork F) where
  family := {
    reg := fun _ _ => Empty
    protocol := fun k => Quantum.ProgrammableRO.wrap
      (AuthenticatedForward.AddrBits (F k) Sid) (AuthenticatedForward.ReplyBits (F k))
      sid (AuthenticatedLayout.Value (P := F k)) ((T k).toQ (LB := fun _ _ => Empty)) }
  network := CertifiedNetworkIdeal.idealRaw F sid
  routedWords :=
    (CertifiedNetworkIdeal.idealRouted F D sid (LA := ControlLend) RegevInstance.control).words

/-- Neither native OT port borrows wires. The split presentation therefore
gives exactly the zero-wire certificate used in the efficiency proof. -/
theorem RegevOT.isQPT_iff :
    (RegevOT sid).IsQPT ↔
      Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((RegevOT sid).family.protocol k) k C)
        (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
        (CertifiedSetupWords.presentation F sid).lend HonestQPTFamily.lendCard) := by
  let cert (card : ∀ k, Fin 2 × controlPorts.input k ⊕ (realNetwork F).query k → ℕ)
      (w : ∀ k q, Sum.elim (controlPorts.partyLend k k) ((realNetwork F).lend k k) q ≃
        Fin (card k q)) :=
    QMachine.IsDepQPTFamily
      (fun k C => Quantum.GlobalPort.bindTarget ((RegevOT sid).family.protocol k) k C)
      (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
      (CertifiedSetupWords.presentation F sid).lend w
  have unique (card) (w) (zero : card = fun _ _ => 0) :
      cert card w ↔ cert (fun _ _ => 0) HonestQPTFamily.lendCard := by
    subst card
    have eq : w = HonestQPTFamily.lendCard (F := F) := by
      funext k q
      apply Equiv.ext
      intro x
      exact Subsingleton.elim _ _
    rw [eq]
  apply unique (fun k => Sum.elim (controlPorts.party.card k) ((RegevOT sid).network.card k))
    (DepWordInterface.lendSum controlPorts.party.lend (RegevOT sid).network.lend)
  funext k q
  cases q <;> rfl

/-- Under Gaussian LWE, the protocol runs in quantum polynomial time and
realizes batch OT with authenticated programming of the global oracle.
One efficient simulator per adversary works for every static corruption set
and every efficient environment with quantum advice. -/
theorem regev_realizes_ot (hard : GaussianLWE) :
    QuantumUC.Realizes
      (setup := GQRO sid)
      (protocol := RegevOT sid)
      (ideal := withProgramming sid IdealBatchOT) := by
  rw [show IdealBatchOT = fun k => BatchOTq.fbatchOT (F k) from
    funext fun k => BatchOTq.IdealBatchOT.ideal_eq_fbatchOT (F k)]
  apply Computational.Global.Realizes.iff_emulatesOn.mpr
  obtain ⟨efficient, secure⟩ := gaussian_global_ot sid (LA := ControlLend) RegevInstance.control
    n_ppt.polynomiallyBounded (fun _ _ _ => le_of_eq List.length_ofFn) hard
  exact ⟨(RegevOT.isQPT_iff sid).mpr efficient, secure⟩

end QromOT
