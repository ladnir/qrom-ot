import EchoOT.BatchOT.Global.PassiveStock
import EchoOT.BatchOT.Global.ReceiverReduced

/-! # Tabulated passive transcript with a single shared scheduling law -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveFlat
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange GlobalLayout
open PassiveRuntime (Active Phase emit)
open ReceiverRuntime (Schedule)
open ReceiverReduced (QState)
variable {P : Params} {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

abbrev Data (P : Params) := Active P × BatchState P

def output (p : Option (FS.Message P) × Active P) (f : BatchState P) := (p.1,p.2,f)

def classical (q : Schedule P) (s : Active P) (f : BatchState P) :
    ProbComp (Option (FS.Message P) × Data P) := do
  match q with
  | .read i => return (if i = 0 then s.fromSender else s.fromReceiver,s,f)
  | .inject _ _ => return (none,s,f)
  | .deliver i =>
    match i,s.phase with
    | 1,.keys => return output (emit (.keys s.v.f1) .response s) f
    | 0,.response => return output (emit (.response (s.v.L,s.v.tg)) .correction s) f
    | 1,.correction =>
      if !f.status.receiverReady then return (none,s,f)
      let u ← ProbComp.uniform (Fin P.n → ZMod 2)
      return output (emit (.correction (s.v.ab,u)) (.payload u) s) f
    | 0,.payload u =>
      if !f.status.senderReady then return (none,s,f)
      let Y ← ProbComp.uniform (Fin P.n → ZMod 2 → P.M)
      return output (emit (.payload (s.v.ζ,Y)) (.finish u Y) s) f
    | 1,.finish u Y => return (none,{s with phase := .done u Y},(backdoorStep .deliver f).2)
    | _,_ => return (none,s,f)

def xor (s : Data P) (d : DeviceState (Wires.card V) Ref Unit)
    (T : Tables P) (h : HashPort) (e : FS.lend P (h.command P) ↪ V) :
    PMF (OuterRep P × QState (Data P) V Ref) :=
  let w := (h.wires P).trans ((Equiv.emptySum Empty _).toEmbedding.trans e)
  let U := xorGate (portAnswer T h)
  (closedHandler V (.inl ⟨_,w,.unitary U⟩) d).map fun (_,d') => (.inr none,s,d')

def act (T : Tables P) : (q : QOp V ⊕ (Σ i, SenderSim.RL P i ↪ V)) →
      StateT (QState (Data P) V Ref) PMF (ReceiverWide.Target P V q)
  | .inl op,(s,d) => (closedHandler V (.inl op) d).map fun (r,d') => (r,s,d')
  | .inr ⟨.inl (i,x),_⟩,(s,d) =>
    let r := inputStep i x s.2
    PMF.pure (r.1,(s.1,r.2),d)
  | .inr ⟨.inr (.inl _),_⟩,(s,d) => PMF.pure (.inl none,s,d)
  | .inr ⟨.inr (.inr (.deliver i)),_⟩,(s,d) =>
    ((classical (.deliver i) s.1 s.2).eval).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr (.read i)),_⟩,(s,d) =>
    ((classical (.read i) s.1 s.2).eval).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr (.inject i m)),_⟩,(s,d) =>
    ((classical (.inject i m) s.1 s.2).eval).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr .main),e⟩,(s,d) => xor s d T .main e
  | .inr ⟨.inr (.inr .bind),e⟩,(s,d) => xor s d T .bind e
  | .inr ⟨.inr (.inr .first),e⟩,(s,d) => xor s d T .first e
  | .inr ⟨.inr (.inr .challenge),e⟩,(s,d) => xor s d T .challenge e

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
def wide (_sid : Sid) (bank : Sid → Tables P) : (q : ReceiverIdealExecution.Port P Sid V) →
    QState (Data P) V Ref → PMF (ReceiverIdealExecution.Reply P Sid V q × QState (Data P) V Ref)
  | .inl op,(s,d) => (closedHandler V (.inl op) d).map (fun (r,d') => (r,s,d'))
  | .inr ⟨.inl (.inl (i,x)),_⟩,((m,f),d) =>
      let r := inputStep i x f
      PMF.pure (r.1,(m,r.2),d)
  | .inr ⟨.inl (.inr q),_⟩,((m,f),d) =>
      (classical q m f).eval.map (fun (r,s') => (r,s',d))
  | .inr ⟨.inr .eval,e⟩,(s,d) =>
      (closedHandler V (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) {tables := bank}))⟩) d).map
        (fun (_,d') => ((),s,d'))

end EchoOT.BatchOT.Global.PassiveFlat
