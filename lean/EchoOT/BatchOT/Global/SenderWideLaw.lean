import EchoOT.BatchOT.Global.SenderRecvLaw
import EchoOT.BatchOT.Global.ReceiverPublicCaller

/-! # The projected local ideal sender with the wide global public query -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderWideLaw
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] [Nonempty P.OutSeed]

def schedule (cfg : SimConfig P) (q : Schedule P) (s : FS.SenderSim.Joint P) :
    ProbComp (Option (FS.Message P) × FS.SenderSim.Joint P) :=
  match q with
  | .deliver i => if i = 1 then FS.SenderSim.deliverStep cfg s else pure (none,s)
  | .inject i m => if i = 0 then Equiv.prodAssoc _ _ _ <$>
      FS.SenderSim.evalRecv cfg {s.1 with fromSender := some m} s.2 m else pure (none,s)
  | .read i => pure (if i = 0 then s.1.fromSender else s.1.fromReceiver,s)

abbrev Joint (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  FS.SenderSim.Joint P × DeviceState (Wires.card W) Ref Unit

def call (bank : Sid → FixedTables.Tables P) (cfg : SimConfig P) :
    (q : _) → StateT (Joint P W Ref) PMF (ReceiverPublicCaller.Input P Sid W q)
  | .inl op,(st,d) => (closedHandler W (.inl op) d).map fun (r,d') => (r,st,d')
  | .inr ⟨.inl (.inl (i,x)),_⟩,(st,d) => PMF.pure ((FS.SenderSim.pollParty i x st).1,
      (FS.SenderSim.pollParty i x st).2,d)
  | .inr ⟨.inl (.inr q),_⟩,(st,d) => (schedule cfg q st).eval.map fun (r,st') => (r,st',d)
  | .inr ⟨.inr .eval,e⟩,(st,d) => (closedHandler W
      (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) {tables := bank}))⟩) d).map
      fun (_,d') => ((),st,d')

end EchoOT.BatchOT.Global.SenderWideLaw
