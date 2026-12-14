import EchoOT.BatchOT.Global.ReceiverWriteSource
import EchoOT.BatchOT.Global.ReceiverSaltBound
import EchoOT.BatchOT.FSReceiverExchange

/-! # The receiver simulator's FS challenge, private salt, and read costs -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverSimPacket
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.HiddenSpike
open FixedTables
open ReceiverCore (Memory)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset]

def challenge (bank : Tables P) (mem : Memory P) (keys : P.Flight1) : P.Seed :=
  bank.challenge (bank.first keys, mem.h)

def flight (encS : ProbComp P.EncCoins) (bank : Tables P) (mem : Memory P)
    (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) : P.Flight4 :=
  let seed := challenge bank mem keys
  ((rowsPart P encS).pkt bank.main mem.r n mem.ξ keys seed,
    tagsO mem.r n bank.main o seed)

def request (encS : ProbComp P.EncCoins) (bank : Tables P) (mem : Memory P)
    (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) : ReceiverWrite.RequestWrite P :=
  ((flight encS bank mem n o keys).1,mem.h)

/-- The event uses the existing simulator's query program and the binding
address carried in its returned F4. The independent F2 digest is written at
that address. It is never used as a substitute for the packet address. -/
theorem read_at_challenge {ι V : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    (encS : ProbComp P.EncCoins) (bank : Tables P) (mem : Memory P)
    (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) (s : M.State)
    (hr : AnswersReads M bank.main bank.bind s) :
    M.runFrom (readReceiverF4 encS mem.r n mem.ξ keys (challenge bank mem keys) o) s =
      pure (flight encS bank mem n o keys,s) :=
  runFrom_readReceiverF4 hr _ _ _ _ _ _ _

omit [Nonempty P.Table] in
@[simp] theorem request_salt (encS : ProbComp P.EncCoins) (bank : Tables P) (mem : Memory P)
    (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) :
    (request encS bank mem n o keys).1.1 = n := rfl

omit [Nonempty P.Table] in
@[simp] theorem correct_write (encS : ProbComp P.EncCoins) (bank : Tables P) (mem : Memory P)
    (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) :
    ReceiverWriteSource.pendingWrite (ReceiverWriteSource.afterF4 mem (flight encS bank mem n o keys)) =
      some (request encS bank mem n o keys) := rfl

/-- Charge a packet-digest read or a quantum packet-digest query. -/
def bindCharge {V : Type} : ℕ ⊕ (QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → ℕ
  | .inr (.inr ⟨.bindRead _,_⟩) | .inr (.inr ⟨.bindQuery,_⟩) => 1
  | _ => 0

omit [Nonempty P.Table] [Nonempty P.Offset] in
private theorem list_zero {V : Type} (l : List P.Addr) (t : P.Table) :
    OracleComp.IsCostBounded (bindCharge (P := P)) (readList (V := V) l t) 0 := by
  induction l generalizing t with
  | nil => exact .pure _ _
  | cons x xs ih =>
    exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun v => ih _

/-- The packet constructor makes finite main-table reads. None looks in the
binding slice, even for the second pass whose addresses depend on the first. -/
theorem flight_bind_cost {V : Type} (encS : ProbComp P.EncCoins) (bank : Tables P)
    (mem : Memory P) (n : P.Salt) (o : P.Check → ZMod 2) (keys : P.Flight1) :
    OracleComp.IsCostBounded bindCharge (readReceiverF4 (V := V) encS mem.r n mem.ξ keys
      (challenge bank mem keys) o) 0 := by
  unfold readReceiverF4 readEval readSet
  refine (list_zero _ _).bind (m := 0) fun _ => ?_
  exact (list_zero _ _).bind (m := 0) fun _ => .pure _ _

/-- The salt of the actual simulator initialization can be sampled last,
with its full private memory kept in the joint law. -/
theorem init_resalt [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
    {α : Type} (k : Memory P → PMF α) :
    (ReceiverCore.controller encS).init.eval.bind k =
      (ReceiverCore.controller encS).init.eval.bind fun m =>
        (Cslib.Probability.PMF.uniformOfFintype P.Salt).bind fun n => k {m with η := n} := by
  simp only [ReceiverCore.controller, ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_const]
  apply congrArg (PMF.bind _)
  funext r
  simp only [PMF.bind_comm (Cslib.Probability.PMF.uniformOfFintype P.Salt)]

end EchoOT.BatchOT.Global.ReceiverSimPacket
