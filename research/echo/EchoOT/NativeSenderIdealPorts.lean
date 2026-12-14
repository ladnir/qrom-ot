module

public import EchoOT.NativeSenderIdealTiming
public import EchoOT.NativeImplementationReceiver
import all EchoOT.NativeImplementationReceiver
import all EchoOT.ReceiverMachinePorts
import all EchoOT.SenderMachine
import all EchoOT.LocalUC
import all EchoOT.Execution

/-!
# Private physical ports of the corrupt-sender simulator

The role drives the ordinary ideal status, sender input and release ports.
It writes only the two typed MR19 entries and reads verifier responses
one address at a time. Its instruction generator receives no table.
-/

public section

namespace EchoOT.NativeSenderIdealPorts

open LocalUC SenderMachine
open NativeImplementation.Receiver (Driver Request)

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)

abbrev Msg := (I.primitives i pub).Message
abbrev Live := Cursor D.oracle i (Ideal.State (Msg D i I pub))
abbrev M := I.ideal i {0} pub

@[expose] def statusRequest : Request D.oracle i :=
  .action (.schedule (I.idealQuery.encode .status))

@[expose] def releaseRequest : Request D.oracle i :=
  .action (.schedule (I.idealQuery.encode .release))

@[expose] def senderRequest (x : Ideal.Input (Msg D i I pub)) : Request D.oracle i :=
  .action (.party 0 ((I.partyInput i pub).encode x))

@[expose] def mrWrite (a v : K i) : Request D.oracle i :=
  .action (.program ((I.program i).encode ⟨D.mrAddress i a,(D.mrAnswer i a).symm v⟩))

theorem schedule_reply (s : Live D i I pub) (q : Ideal.Schedule) :
    let t := sideStep (M D i I pub) s (.schedule (I.idealQuery.encode q))
    t.endpoint = (Ideal.scheduleStep q s.endpoint).2 ∧
    t.table = s.table ∧ t.next = s.next ∧ t.sideLeft = s.sideLeft - 1 ∧
    ReceiverMachine.Ports.response I.idealReply t.mail = some (Ideal.scheduleStep q s.endpoint).1 := by
  simp only [M,sideStep,LocalUC.Instance.ideal,Codec.decode_encode,call,Execution.ideal,Execution.route,
    Prod.map,acknowledge,encodeReply,ReceiverMachine.Ports.response]
  repeat' constructor

theorem sender_reply (s : Live D i I pub) (x : Ideal.Input (Msg D i I pub)) :
    let t := sideStep (M D i I pub) s (.party 0 ((I.partyInput i pub).encode x))
    t.endpoint = (Ideal.inputStep 0 x s.endpoint).2 ∧
    t.table = s.table ∧ t.next = s.next ∧ t.sideLeft = s.sideLeft - 1 ∧ t.mail = .reply [] := by
  simp only [M,sideStep,routeWord,LocalUC.Instance.ideal,Codec.decode_encode,call,Execution.ideal,
    Execution.route,Finset.mem_singleton_self,↓reduceIte,Prod.map,acknowledge,encodeReply,Ideal.sender_no_output]
  repeat' constructor

theorem mrWrite_reply (s : Live D i I pub) (a v : K i) :
    let t := ((mrWrite D i I a v).execute (M D i I pub) s).2
    t.table = D.oracle.write i s.table (D.mrAddress i a) ((D.mrAnswer i a).symm v) ∧
      t.endpoint = s.endpoint ∧ t.next = s.next ∧ t.sideLeft = s.sideLeft - 1 ∧ t.mail = .reply [true] := by
  simp only [mrWrite,Request.execute,M,sideStep,LocalUC.Instance.ideal,Option.bind_some,Codec.decode_encode,acknowledge]
  repeat' constructor

def verifier {X Y : Type} (p : ProofInterface.Action (Q i) (V i) false X)
    (next : X → Driver D.oracle i Y) : Driver D.oracle i Y :=
  match p with
  | .done x => next x
  | .read a after => .step (.oracle (D.proofAddress i a)) fun answer =>
      verifier (after (D.proofAnswer i a answer)) next
  | .program permit _ _ _ => nomatch permit

def lower {X : Type} : Program (K i) (Q i) (V i) (Msg D i I pub) X → Driver D.oracle i X
  | .done x => .done x
  | .status next => .step (statusRequest D i I) fun mail =>
    lower (next ((ReceiverMachine.Ports.response I.idealReply mail).getD .waiting))
  | .write a v next => .step (mrWrite D i I a v) fun _ => lower next
  | .verify p next => verifier D i p (fun ok => lower (next ok))
  | .offer l r next => .step (senderRequest D i I pub (.offer l r)) fun _ => lower next
  | .abort next => .step (senderRequest D i I pub .abort) fun _ => lower next
  | .release next => .step (releaseRequest D i I) fun _ => lower next

def project {X : Type} (res : X × Live D i I pub) :
    X × ProofInterface.Tables (K i) (Q i) (V i) × Ideal.State (Msg D i I pub) :=
  (res.1,D.tables i res.2.table,res.2.endpoint)

/-! Proof reads do not alter the live table or the ideal receiver state. -/

theorem verifier_run [DecidableEq (Q i)] {X Y : Type} (s : Live D i I pub)
    (p : ProofInterface.Action (Q i) (V i) false X) (next : X → Driver D.oracle i Y) :
    ∃ t : Live D i I pub, t.table = s.table ∧ t.endpoint = s.endpoint ∧
      (verifier D i p next).run (M D i I pub) s =
        (next (p.run (D.tables i s.table).2).1).run (M D i I pub) t := by
  induction p generalizing s with
  | done x => exact ⟨s,rfl,rfl,rfl⟩
  | read a after ih =>
    let t := sideStep (M D i I pub) s .invalid
    let v := D.proofAnswer i a (s.table (D.proofAddress i a))
    obtain ⟨r,table,ideal,eq⟩ := ih v t
    refine ⟨r,table,ideal,?_⟩
    change (verifier D i (after v) next).run (M D i I pub) t =
      (next ((after ((D.tables i s.table).2 a)).run (D.tables i s.table).2).1).run (M D i I pub) r
    rw [D.proof_table_apply]
    exact eq
  | program permit => cases permit

set_option backward.isDefEq.respectTransparency false in
/-- Running the encoded driver through the live ideal cursor implements the
sender program, including its retained dependent table and ideal state. -/
theorem lower_run [DecidableEq (K i)] [DecidableEq (Q i)] {X : Type}
    (s : Live D i I pub) (p : Program (K i) (Q i) (V i) (Msg D i I pub) X) :
    project D i I pub ((lower D i I pub p).run (M D i I pub) s) = p.run (D.tables i s.table) s.endpoint := by
  induction p generalizing s with
  | done x => rfl
  | status next ih =>
    let t := sideStep (M D i I pub) s (.schedule (I.idealQuery.encode .status))
    obtain ⟨st,tab,_,_,ans⟩ := schedule_reply D i I pub s .status
    change project D i I pub
        ((lower D i I pub (next ((ReceiverMachine.Ports.response I.idealReply t.mail).getD .waiting))).run
          (M D i I pub) t) = _
    rw [show ReceiverMachine.Ports.response I.idealReply t.mail = _ from ans,Option.getD_some,ih,tab,st]
    rfl
  | write a v next ih =>
    let t := ((mrWrite D i I a v).execute (M D i I pub) s).2
    obtain ⟨tab,st,_,_,_⟩ := mrWrite_reply D i I pub s a v
    change project D i I pub ((lower D i I pub next).run (M D i I pub) t) = _
    rw [ih,show t.table = _ from tab,SenderMachine.Native.write_tables,show t.endpoint = _ from st]
    rfl
  | verify p next ih =>
    obtain ⟨r,tab,st,eq⟩ := verifier_run D i I pub s p (fun b => lower D i I pub (next b))
    simp only [lower,eq,ih,tab,st,Program.run]
  | offer l r next ih =>
    let t := sideStep (M D i I pub) s (.party 0 ((I.partyInput i pub).encode (.offer l r)))
    obtain ⟨st,tab,_,_,_⟩ := sender_reply D i I pub s (.offer l r)
    change project D i I pub ((lower D i I pub next).run (M D i I pub) t) = _
    rw [ih,show t.table = _ from tab,show t.endpoint = _ from st]
    rfl
  | abort next ih =>
    let t := sideStep (M D i I pub) s (.party 0 ((I.partyInput i pub).encode .abort))
    obtain ⟨st,tab,_,_,_⟩ := sender_reply D i I pub s .abort
    change project D i I pub ((lower D i I pub next).run (M D i I pub) t) = _
    rw [ih,show t.table = _ from tab,show t.endpoint = _ from st]
    rfl
  | release next ih =>
    let t := sideStep (M D i I pub) s (.schedule (I.idealQuery.encode .release))
    obtain ⟨st,tab,_,_,_⟩ := schedule_reply D i I pub s .release
    change project D i I pub ((lower D i I pub next).run (M D i I pub) t) = _
    rw [ih,show t.table = _ from tab,show t.endpoint = _ from st]
    rfl

end EchoOT.NativeSenderIdealPorts
