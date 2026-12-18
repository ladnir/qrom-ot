import QromOT.Grouped.Certified
import QromOT.Efficiency.Simulator.Link.Elementary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

theorem read_not_elementary (k : ℕ) (i : Fin 2) (x : (shape k).Address)
    (hw : 3 < (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width) :
    ¬ OracleComp.QueriesSatisfy IsElementaryReq ((encoding (Sid := Sid) k).read sid i x) := by
  intro h
  unfold Encoding.read at h
  have h' := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
  exact (Nat.not_le_of_gt hw) (QromOT.BatchOT.Global.CertifiedSimElementary.elementary_arity h')

#check @Encoding.real
example (k : ℕ) : (shape k).G = Fin (n k) := rfl
#print QromOT.BatchOT.Grouped.Shape.Memory
#check @answerSize
end QromOT.BatchOT.Grouped.Lattice.FourWay
