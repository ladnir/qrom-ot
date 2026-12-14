import QromOT.Efficiency.Network.Ports
import QromOT.Efficiency.Setup.Deployment
import QromOT.Global.Authenticated.Forward

/-! # The ideal OT backdoor and programming network -/

noncomputable section

namespace QromOT.BatchOT.Global.CertifiedNetworkIdeal

open Cslib Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout
open CertifiedNetworkCodecs CertifiedNetworkPorts

def backdoorEquiv : OTBackdoor ≃ Fin 3 where
  toFun | .query => 0 | .deliver => 1 | .abort => 2
  invFun i := ![.query,.deliver,.abort] i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def backdoor : BitCode OTBackdoor :=
  (BitCode.fin 3 2 (by decide)).transfer backdoorEquiv

def statusEquiv : OTStatus ≃ Bool × Bool × Bool × Bool where
  toFun s := (s.senderReady,s.receiverReady,s.delivered,s.aborted)
  invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

def status : BitCode OTStatus :=
  (BitCode.bool.prod (BitCode.bool.prod (BitCode.bool.prod BitCode.bool))).transfer statusEquiv

def replyEquiv : OTBackdoorReply ≃ Option OTStatus where
  toFun | .ack => none | .status s => some s
  invFun | none => .ack | some s => .status s
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def backdoorReply : BitCode OTBackdoorReply := (option status).transfer replyEquiv

def backdoorPort : WordPort OTBackdoor OTBackdoorReply :=
  port backdoor backdoorReply .query .ack

variable {Sid : Type} [Session Sid]

/-- The private programming port shares the public setup's list framing.
Arbitrary-length batches remain admissible and repeats preserve their order. -/
def writesPort (P : Params) (target : Sid) : WordPort (Writes (Value (P := P))) Bool where
  query := encList (CertifiedSetupWords.entryEnc P target)
  queryDecoder :=
    { decode := CertifiedSetupWords.writesDecode P target
      decode_enc := CertifiedSetupWords.writesDecode_enc target
      computable := by
        have h := ((ComputableInPolyTime.filter (CertifiedSetupWords.inCode_poly (CertifiedSetupWords.entryEnc P target))).comp
          computableInPolyTime_frames).of_enc_eq
          (encD := encList (CertifiedSetupWords.entryEnc P target))
          (g := CertifiedSetupWords.writesDecode P target)
          (fun w => (CertifiedSetupWords.writesNorm_eq target w).symm)
        exact h.exists_degree }
  reply := word BitCode.bool
  replyDecoder := decoder BitCode.bool false

def idealPort (P : Params) (target : Sid) : WordPort (AuthenticatedForward.Back P) AuthenticatedForward.Reply :=
  backdoorPort.sum (writesPort P target)

variable (F : ℕ → Params) (D : ∀ k, Fields (F k))

def idealNetwork : Network where
  query k := AuthenticatedForward.Back (F k)
  reply _ := AuthenticatedForward.Reply
  lend k := AuthenticatedForward.BackL (F k)

def idealRaw (target : Sid) : RawPort (idealNetwork F) :=
  ⟨DepWordInterface.net (fun k => idealPort (F k) target), fun _ _ => 0,
    fun _ q => by
      cases q <;> exact (show Empty ≃ Fin 0 from Equiv.equivOfIsEmpty _ _)⟩

def idealRouted (target : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (A : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k))) :
    RoutedPort (boundary F D A) (idealNetwork F) :=
  RoutedPort.withLending (boundary F D A) (idealRaw F target)
    (DepWordInterface.net (fun k => (partyPort F D k).sum (idealPort (F k) target)))

end QromOT.BatchOT.Global.CertifiedNetworkIdeal
