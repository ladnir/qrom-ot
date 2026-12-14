import QromOT.Regev.Oracle.Frame
import QromOT.Regev.Encoding.Reply

/-! # Typed coordinates for the two banks of the global oracle -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq FS.Growing CertifiedPartyUniform

def argCode (P : Params) : (i : ForeignSeed.Kind) → BitCode (ForeignSeed.Arg P i)
  | .inl d => inCode P d
  | .inr none => packetCode P
  | .inr (some false) => flight1Code P
  | .inr (some true) => digestsCode P.wb

variable (R : Row)

theorem argWidth (i : ForeignSeed.Kind) : HasWidth (fun k => argCode (params R k) i) := by
  rcases i with d | (_ | (_ | _))
  · exact RegevField.inputWidth R d
  · exact RegevField.packetWidth R
  · exact RegevField.flight1Width R
  · exact RegevField.digestsWidth

theorem argValidity (i : ForeignSeed.Kind) :
    HasValidation (fun k => argCode (params R k) i) := by
  rcases i with d | (_ | (_ | _))
  · exact RegevField.inputValidity R d
  · exact RegevField.packetValidity R
  · exact RegevField.flight1Validity R
  · exact RegevField.digestsValidity

def coord (k : ℕ) : CertifiedHash.Codecs (params R k) := fun i =>
  { addressWidth := (argCode (params R k) i).width
    replyWidth := (RegevField.replyCode R k i).width
    address := (argCode (params R k) i).enc
    reply := (Equiv.ofBijective (RegevField.replyCode R k i).enc
      ⟨(RegevField.replyCode R k i).enc.injective, RegevField.replyFull R k i⟩).symm }

end QromOT.BatchOT.Global.RegevGates
