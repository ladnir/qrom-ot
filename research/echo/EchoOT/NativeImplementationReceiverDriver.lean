module

public import EchoOT.NativeImplementationReceiver

/-!
# Encoded receiver request replay

The controller can reconstruct its current instruction from the issued
command and its private, chronological reply log. The replay function has
no oracle table or ideal endpoint argument.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC

def decodeMail : Word → Option Mail
  | [false,false] => some .start
  | false :: true :: w => some (.reply w)
  | true :: false :: w => some (.message w)
  | [true,true] => some .inactive
  | _ => none

@[simp] theorem decodeMail_word (mail : Mail) :
    decodeMail mail.word = some mail := by cases mail <;> rfl

/-- The native response bits decode to the typed value at that address.
Only the physical port has access to those bits in the live run. -/
structure ResponseCodec (O : Oracle) where
  read : ∀ n (a : O.Address n), Word → Option (O.Value n a)
  onEncoding : ∀ n (a : O.Address n) (v : O.Value n a),
    read n a (List.ofFn (O.encode n a v)) = some v

@[expose] def Request.encodeReply {O : Oracle} {n : ℕ} (q : Request O n) : q.Reply → Word :=
  match q with
  | .oracle a => fun v => List.ofFn (O.encode n a v)
  | .action _ => Mail.word

@[expose] def Request.decodeReply {O : Oracle} {n : ℕ} (C : ResponseCodec O) (q : Request O n) :
    Word → Option q.Reply :=
  match q with
  | .oracle a => C.read n a
  | .action _ => decodeMail

@[simp] theorem Request.decode_encoded {O : Oracle} {n : ℕ} (C : ResponseCodec O)
    (q : Request O n) (v : q.Reply) : q.decodeReply C (q.encodeReply v) = some v := by
  cases q with
  | oracle a => exact C.onEncoding n a v
  | action _ => exact decodeMail_word v

inductive Current (O : Oracle) (n : ℕ) (X : Type) where
  | ask (q : Request O n)
  | done (x : X)
  | invalid

@[expose] def Driver.peek {O : Oracle} {n : ℕ} {X : Type} (C : ResponseCodec O) :
    Driver O n X → List Word → Current O n X
  | .done x, [] => .done x
  | .done _, _ :: _ => .invalid
  | .step q _, [] => .ask q
  | .step q next, w :: ws =>
    match q.decodeReply C w with
    | some reply => (next reply).peek C ws
    | none => .invalid

def Driver.log {O : Oracle} {n : ℕ} {T X : Type} (M : Endpoint O n T) (s : Cursor O n T) :
    Driver O n X → List Word
  | .done _ => []
  | .step q next =>
    let (reply,t) := q.execute M s
    q.encodeReply reply :: (next reply).log M t

theorem Driver.peek_log {O : Oracle} {n : ℕ} {T X : Type} (C : ResponseCodec O)
    (M : Endpoint O n T) (s : Cursor O n T) (p : Driver O n X) :
    p.peek C (p.log M s) = .done (p.run M s).1 := by
  induction p generalizing s with
  | done => rfl
  | step q next ih =>
    simp only [Driver.log, Driver.peek, Driver.run, Request.decode_encoded]
    exact ih _ _

theorem Driver.peek_prefix {O : Oracle} {n : ℕ} {T X : Type} (C : ResponseCodec O)
    (M : Endpoint O n T) (s : Cursor O n T) (p : Driver O n X)
    (j : ℕ) (live : j < (p.log M s).length) :
    ∃ q, p.peek C ((p.log M s).take j) = .ask q := by
  induction p generalizing j s with
  | done => simp [Driver.log] at live
  | step q next ih =>
    cases j with
    | zero => exact ⟨q,rfl⟩
    | succ j =>
      have tail : j < ((next (q.execute M s).1).log M (q.execute M s).2).length := by
        simpa only [Driver.log, List.length_cons, Nat.succ_lt_succ_iff] using live
      obtain ⟨q', running⟩ := ih _ _ j tail
      exact ⟨q', by simpa only [Driver.log, List.take_succ_cons, Driver.peek, Request.decode_encoded]
        using running⟩

def Driver.current {O : Oracle} {n : ℕ} {X : Type} : Driver O n X → Current O n X
  | .done x => .done x
  | .step q _ => .ask q

def Driver.runPrefix {O : Oracle} {n : ℕ} {T X : Type} (M : Endpoint O n T) :
    ℕ → Cursor O n T → Driver O n X → Driver O n X × Cursor O n T
  | 0, s, p => (p,s)
  | _+1, s, .done x => (.done x,s)
  | j+1, s, .step q next =>
    let (reply,t) := q.execute M s
    (next reply).runPrefix M j t

/-- Every replayed log prefix names exactly the next native command on the
live cursor path, including prefixes whose physical calls rewrote a table. -/
theorem Driver.peek_runPrefix {O : Oracle} {n : ℕ} {T X : Type} (C : ResponseCodec O)
    (M : Endpoint O n T) (p : Driver O n X) (s : Cursor O n T) (j : ℕ) :
    p.peek C ((p.log M s).take j) = (p.runPrefix M j s).1.current := by
  induction p generalizing s j with
  | done x => cases j <;> rfl
  | step q next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [Driver.peek, Driver.log, List.take_succ_cons, Request.decode_encoded, Driver.runPrefix]
      exact ih _ _ _

end EchoOT.NativeImplementation.Receiver
