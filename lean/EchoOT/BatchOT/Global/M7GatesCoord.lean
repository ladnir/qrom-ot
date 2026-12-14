import EchoOT.BatchOT.Global.M7GatesFrame
import EchoOT.BatchOT.Global.M7FieldReply

/-! # Typed coordinates for the two banks of the global oracle -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS.Growing38 M6PartyUniform

def argCode (P : Params) : (i : ForeignSeed.Kind) → BitCode (ForeignSeed.Arg P i)
  | .inl d => inCode P d
  | .inr none => packetCode P
  | .inr (some false) => flight1Code P
  | .inr (some true) => digestsCode P.wb

variable (R : Row)

theorem argWidth (i : ForeignSeed.Kind) : HasWidth (fun k => argCode (params R k) i) := by
  rcases i with d | (_ | (_ | _))
  · exact M7Field.inputWidth R d
  · exact M7Field.packetWidth R
  · exact M7Field.flight1Width R
  · exact M7Field.digestsWidth

theorem argValidity (i : ForeignSeed.Kind) :
    HasValidation (fun k => argCode (params R k) i) := by
  rcases i with d | (_ | (_ | _))
  · exact M7Field.inputValidity R d
  · exact M7Field.packetValidity R
  · exact M7Field.flight1Validity R
  · exact M7Field.digestsValidity

def coord (k : ℕ) : M6Hash.Codecs (params R k) := fun i =>
  { addressWidth := (argCode (params R k) i).width
    replyWidth := (M7Field.replyCode R k i).width
    address := (argCode (params R k) i).enc
    reply := (Equiv.ofBijective (M7Field.replyCode R k i).enc
      ⟨(M7Field.replyCode R k i).enc.injective, M7Field.replyFull R k i⟩).symm }

end EchoOT.BatchOT.Global.M7Gates
