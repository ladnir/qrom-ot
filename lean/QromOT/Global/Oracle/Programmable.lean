import QromOT.Global.Oracle.FourPortQuery
import QromOT.Global.Oracle.FixedTables
import QromOT.Security.OracleSimulation.Writes

/-! # The shared programmable global hash functionality

The public interface is one coherent query. The control interface is reserved for
authenticated registration and programming routes. The base tables exist before any
public query or registration.
-/

noncomputable section
namespace QromOT.BatchOT.Global.Programmable
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting FourPort FixedTables

inductive Public | eval
abbrev PublicLend (a b : ℕ) (_ : Public) := Fin (a+b)
abbrev PublicSpec (_ : Public) := Unit

inductive Role | sender | receiver
  deriving DecidableEq

/-- The sender programs two H and two F addresses per row. The receiver
programs a single packet-digest address in the bind domain. -/
inductive Batch (P : Params)
  | sender (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) (K : P.Row → ZMod 2 → P.Key)
  | receiver (x : P.Packet) (v : BitVec P.wb)

def Batch.role {P : Params} : Batch P → Role
  | .sender .. => .sender
  | .receiver .. => .receiver

inductive Control (P : Params) (Sid : Type)
  | register (sid : Sid) (role : Role)
  | program (sid : Sid) (batch : Batch P)
  | installFresh (sid : Sid) (batch : Batch P)

abbrev ControlLend (P : Params) (Sid : Type) (_ : Control P Sid) := Empty
abbrev ControlSpec (P : Params) (Sid : Type) (_ : Control P Sid) := Bool

abbrev Request (P : Params) (Sid : Type) := Public ⊕ Control P Sid
abbrev Lend (P : Params) (Sid : Type) (a b : ℕ) := Sum.elim (PublicLend a b) (ControlLend P Sid)
abbrev Spec (P : Params) (Sid : Type) := PublicSpec ⊕ₒ ControlSpec P Sid

structure State (P : Params) (Sid : Type) where
  tables : Sid → Tables P
  registered : Sid → Option Role := fun _ => none
  spent : Sid → Bool := fun _ => false

variable {P : Params} {Sid : Type} {a b : ℕ}

def Batch.apply (c : Batch P) (T : Tables P) : Tables P :=
  match c with
  | .sender f z K => { T with main := fun x => (Compact.firstWrite f z K x).getD (T.main x) }
  | .receiver x v => { T with bind := Function.update T.bind x v }

def portAnswer (T : Tables P) : (h : HashPort) → Word (h.inputBits P) → Word (h.outputBits P)
  | .main => mainFun P T.main
  | .bind => bindFun P T.bind
  | .first => FS.onBits (fun x => bitVecEquiv P.wb (T.first x))
  | .challenge => FS.onBits (fun x : FS.Digests P => code P.Seed (T.challenge x))

/-- The coherent address determines the session, even before registration.
Invalid public encodings have zero answer. -/
def answer (L : Layout P Sid a b) (st : State P Sid) (x : Word a) : Word b :=
  match L.decode x with
  | none => 0
  | some (s,h) => Fin.append (portAnswer (st.tables s) h (L.address h x)) 0 ∘ (L.wires h).symm

variable [DecidableEq Sid]

def register (st : State P Sid) (s : Sid) (r : Role) : Bool × State P Sid :=
  if (st.registered s).isNone then (true,{ st with registered := Function.update st.registered s (some r) })
  else (false,st)

/-- Check the registered role and its one-use budget before applying the whole batch.
There is no intermediate oracle state within an activation. -/
def program (st : State P Sid) (s : Sid) (c : Batch P) : Bool × State P Sid :=
  if st.registered s = some c.role ∧ st.spent s = false then
    (true,{ st with tables := Function.update st.tables s (c.apply (st.tables s)), spent := Function.update st.spent s true })
  else (false,st)

/-- Register and conditionally program within one trusted control activation. -/
def installFresh (st : State P Sid) (s : Sid) (c : Batch P) : Bool × State P Sid :=
  let r := register st s c.role
  if r.1 then program r.2 s c else r

def controlStep (c : Control P Sid) (st : State P Sid) : Bool × State P Sid :=
  match c with
  | .register s r => register st s r
  | .program s p => program st s p
  | .installFresh s p => installFresh st s p

/-- Both worlds use the same resource. The initial table sampler is explicit
and may use the exact independent finite-table law below. -/
def resource (L : Layout P Sid a b) (sample : ProbComp (Sid → Tables P)) :
    QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (Lend P Sid a b) (Spec P Sid) where
  State := State P Sid
  init := (fun t => { tables := t }) <$> sample
  handle
    | .inl .eval => fun st => do
      let _ ← ProbOracleComp.query (.inl ⟨a+b, Function.Embedding.inr, .unitary (xorGate (answer L st))⟩)
      pure ((),st)
    | .inr c => fun st => pure (controlStep c st)

/-- Eager sampling of independent native table families for every session. This is an exact
ideal setup law over finite types. Its enumeration does not provide a running-time bound. -/
def independentTables (P : Params) (Sid : Type) [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed] :
    ProbComp (Sid → Tables P) := by
  classical
  letI : Fintype P.BindTable := inferInstance
  exact do
    let main ← ProbComp.uniform (Sid → P.Table)
    let bind ← ProbComp.uniform (Sid → P.BindTable)
    let first ← ProbComp.uniform (Sid → P.Flight1 → BitVec P.wb)
    let challenge ← ProbComp.uniform (Sid → FS.Digests P → P.Seed)
    return fun s => ⟨main s,bind s,first s,challenge s⟩

theorem register_tables (st : State P Sid) (s : Sid) (r : Role) :
    (register st s r).2.tables = st.tables := by
  simp only [register]
  split <;> rfl

theorem register_duplicate (st : State P Sid) (s : Sid) (r : Role)
    (done : (st.registered s).isSome) : register st s r = (false,st) := by
  cases h : st.registered s <;> simp [h] at done ⊢
  simp [register,h]

theorem program_rejected (st : State P Sid) (s : Sid) (c : Batch P)
    (bad : st.registered s ≠ some c.role ∨ st.spent s = true) :
    program st s c = (false,st) := by
  rcases bad with h | h <;> simp [program,h]

theorem program_scope (st : State P Sid) (s t : Sid) (c : Batch P) (h : t ≠ s) :
    (program st s c).2.tables t = st.tables t := by
  simp only [program]
  split <;> simp [Function.update,h]

theorem program_at (st : State P Sid) (s : Sid) (c : Batch P)
    (hr : st.registered s = some c.role) (hf : st.spent s = false) :
    program st s c =
      (true,{ st with tables := Function.update st.tables s (c.apply (st.tables s)), spent := Function.update st.spent s true }) := by
  simp [program,hr,hf]

theorem program_twice (st : State P Sid) (s : Sid) (c d : Batch P)
    (hr : st.registered s = some c.role) (hf : st.spent s = false) :
    program (program st s c).2 s d = (false,(program st s c).2) := by
  apply program_rejected
  right
  simp [program_at st s c hr hf]

theorem answer_program_other (L : Layout P Sid a b) (st : State P Sid) (s t : Sid) (c : Batch P)
    (x : Word a) (h : t ≠ s) (hd : (L.decode x).map Prod.fst = some t) :
    answer L (program st s c).2 x = answer L st x := by
  cases he : L.decode x with
  | none => simp [he] at hd
  | some q =>
    obtain ⟨t',h'⟩ := q
    have e : t' = t := by simpa [he] using hd
    subst t'
    simp [answer,he,program_scope st s t c h]

/-- The actual public activation, at registered or unregistered states. -/
theorem eval_handle (L : Layout P Sid a b) (sample : ProbComp (Sid → Tables P))
    (st : State P Sid) :
    ((resource L sample).handle (.inl .eval)).run st = (do
      let _ ← ProbOracleComp.query (.inl ⟨a+b, Function.Embedding.inr, .unitary (xorGate (answer L st))⟩)
      pure ((),st)) := rfl

theorem control_handle (L : Layout P Sid a b) (sample : ProbComp (Sid → Tables P))
    (c : Control P Sid) (st : State P Sid) :
    ((resource L sample).handle (.inr c)).run st = pure (controlStep c st) := rfl

theorem register_fresh (st : State P Sid) (s : Sid) (r : Role) (h : st.registered s = none) :
    (register st s r).1 = true ∧ (register st s r).2.registered s = some r ∧
      (register st s r).2.spent = st.spent := by
  simp [register,h]

theorem program_at_tables (st : State P Sid) (s : Sid) (c : Batch P)
    (hr : st.registered s = some c.role) (hf : st.spent s = false) :
    (program st s c).2.tables s = c.apply (st.tables s) := by
  simp [program_at st s c hr hf]

theorem answer_register (L : Layout P Sid a b) (st : State P Sid) (s : Sid) (r : Role)
    (x : Word a) : answer L (register st s r).2 x = answer L st x := by
  unfold answer
  rw [register_tables]

theorem answer_program_here (L : Layout P Sid a b) (st : State P Sid) (s : Sid) (c : Batch P)
    (hr : st.registered s = some c.role) (hf : st.spent s = false)
    (h : HashPort) (x : Word a) (hd : L.decode x = some (s,h)) :
    answer L (program st s c).2 x =
      Fin.append (portAnswer (c.apply (st.tables s)) h (L.address h x)) 0 ∘ (L.wires h).symm := by
  simp [answer, hd, program_at_tables st s c hr hf]

theorem receiver_bind_written (T : Tables P) (x : P.Packet) (v : BitVec P.wb) :
    ((Batch.receiver x v).apply T).bind x = v := by
  simp [Batch.apply]

theorem receiver_bind_other (T : Tables P) (x y : P.Packet) (v : BitVec P.wb) (h : y ≠ x) :
    ((Batch.receiver x v).apply T).bind y = T.bind y := by
  simp [Batch.apply,Function.update,h]

theorem sender_main_at (T : Tables P) (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (x : P.Addr) :
    ((Batch.sender f z K).apply T).main x = (Compact.firstWrite f z K x).getD (T.main x) := rfl

theorem sender_main_other (T : Tables P) (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (x : P.Addr) (h : Compact.firstWrite f z K x = none) :
    ((Batch.sender f z K).apply T).main x = T.main x := by
  simp [sender_main_at,h]

theorem portAnswer_native (st : FS.State P) (h : HashPort) :
    portAnswer (ofState st) h = HashPort.answer P st h := by cases h <;> rfl

theorem installFresh_success (st : State P Sid) (s : Sid) (c : Batch P)
    (fresh : st.registered s = none) (unused : st.spent s = false) :
    installFresh st s c = (true,(program (register st s c.role).2 s c).2) := by
  have h := register_fresh st s c.role fresh
  simp only [installFresh, h.1, ite_true]
  have hu : (register st s c.role).2.spent s = false := by rw [h.2.2,unused]
  rw [program_at _ s c h.2.1 hu]

theorem installFresh_duplicate (st : State P Sid) (s : Sid) (c : Batch P)
    (done : (st.registered s).isSome) : installFresh st s c = (false,st) := by
  simp [installFresh,register_duplicate st s c.role done]

private def branchH (f : P.Flight1) (i : P.Row × ZMod 2) : P.Addr :=
  ⟨.addrH,(i.1, i.2, (f i.1).1, (f i.1).2 i.2)⟩

private def branchF (z : P.Row → ZMod 2 → P.Pad) (i : P.Row × ZMod 2) : P.Addr :=
  ⟨.addrF,(i.1, i.2, z i.1 i.2)⟩

/-- Explicit finite write set of the sender's branch-key batch. -/
def senderAddresses (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) : Finset P.Addr :=
  Finset.univ.image (branchH f) ∪ Finset.univ.image (branchF z)

theorem senderAddresses_le (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) :
    (senderAddresses f z).card ≤ 4 * Fintype.card P.Row := by
  unfold senderAddresses
  calc
    _ ≤ ((Finset.univ : Finset (P.Row × ZMod 2)).image (branchH f)).card +
        ((Finset.univ : Finset (P.Row × ZMod 2)).image (branchF z)).card :=
      Finset.card_union_le _ _
    _ ≤ 2 * Fintype.card (P.Row × ZMod 2) := by
      simpa [two_mul] using Nat.add_le_add
        (Finset.card_image_le (s := (Finset.univ : Finset (P.Row × ZMod 2))) (f := branchH f))
        (Finset.card_image_le (s := (Finset.univ : Finset (P.Row × ZMod 2))) (f := branchF z))
    _ = _ := by simp; omega

theorem senderAddresses_complete (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (x : P.Addr)
    (hw : (Compact.firstWrite f z K x).isSome) : x ∈ senderAddresses f z := by
  obtain ⟨d,x⟩ := x
  cases d <;> simp only [Compact.firstWrite, Option.isSome_none, Bool.false_eq_true] at hw
  · obtain ⟨i,a,t,v⟩ := x
    split at hw
    · rename_i h
      change t = (f i).1 ∧ v = (f i).2 a at h
      obtain ⟨rfl,rfl⟩ := h
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩
    · simp at hw
  · obtain ⟨i,a,t⟩ := x
    split at hw
    · rename_i h
      change t = z i a at h
      subst t
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩
    · simp at hw

end QromOT.BatchOT.Global.Programmable
