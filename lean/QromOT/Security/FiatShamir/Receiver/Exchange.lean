import QromOT.Protocol.FiatShamirProtocol
import QromOT.Security.Receiver.World

/-! # Generating the four-round sender's reply through the interactive sender

With a corrupted receiver the six-round proof already allows the challenge to
depend on the sender's packet digest and on quantum oracle queries made before
the key message. Between the two internal activations the adapter computes the
challenge using its own fixed FS tables. -/
noncomputable section
namespace QromOT.BatchOT.FS.ReceiverExchange
open QromOT.BatchOTq Cslib Cslib.Crypto.Protocols.UC
variable {P : Params}

def encode : Message P → Flight P
  | .keys K => .f1 K
  | .response f => .f4 f
  | .correction u => .f5 u
  | .payload y => .f6 y

def decode : Flight P → Option (Message P)
  | .f1 K => some (.keys K)
  | .f4 f => some (.response f)
  | .f5 u => some (.correction u)
  | .f6 y => some (.payload y)
  | _ => none

abbrev Spec (P : Params) := netSpec (Flight P) (NetR P)

/-- A single activation by the external caller. Only a new key message that
receives a digest requires a second internal activation. -/
def exchange (H : Hashes P) (m : Message P) : ProbOracleComp (Spec P) (Option (Message P)) := do
  let out ← ProbOracleComp.query (spec := Spec P) (encode m)
  match m, out with
  | .keys K, some (.f2 h) =>
    let f ← ProbOracleComp.query (spec := Spec P) (.f3 (H.challenge (H.first K,h)))
    return f.bind decode
  | _, _ => return out.bind decode

def senderState (s : State P) : SState P where
  coins := s.s
  msgs := s.pairs
  out := s.fromSender.map encode
  phase := if s.sentPayload then .done else
    match s.sender with
    | none => .wait1
    | some reply => .wait5 reply

/-- The interactive sender with its tables fixed. The real six-round machine
performs exactly this computation on an injection from the receiver. -/
def sender (T : P.Table) (G : P.BindTable) (initial : SState P) :
    Machine OracleSpec.empty (Spec P) where
  State := SState P
  init := pure initial
  handle m := fun s => pure (senderOn T G s m)

private theorem runExchange (s : State P) (initial : SState P) (m : Message P) :
    ((sender s.T s.bind initial).runFrom (exchange s.H m) (senderState s)) =
    pure (let x := senderStep {s with fromReceiver := some m}; (x.1,senderState x.2)) := by
  obtain ⟨T,G,H,r,sc,c,p,rc,st,b,out,inbox⟩ := s
  cases m <;> cases st <;> cases b <;> cases p <;> rfl

/-- The answer and stored six-round sender state agree for every outer message,
including out-of-order messages and a correction arriving before the payload
inputs. The hashes are fixed arbitrary functions throughout the exchange. -/
theorem injection (s : State P) (m : Message P) :
    ((sender s.T s.bind (senderState s)).runFrom (exchange s.H m) (senderState s)) =
    pure (let x := senderStep {s with fromReceiver := some m}; (x.1,senderState x.2)) :=
  runExchange s _ m

end QromOT.BatchOT.FS.ReceiverExchange
