import QromOT.Grouped.Certified.Seeded.Steps
import QromOT.Grouped.PublicCorrection

/-! # The both-honest book machine with lazily read table values

With both parties honest, the honest column test (`honestView`) runs the caller against the
*book* machine `PublicRun.act F` (`PublicRun.showBook`), whose public messages are the entries of
the book `F = mode fake (story T s k b v)`: the first message `k`, the reply `respond T s k`, the
correction for each choice, and the payload `send T s M δ u` for each choice and pair of messages.
As a function of the table the whole book depends on exponentially many cells (one payload per
choice and pair), but an execution only ever shows the reply and **one** payload.

`lazyStep` is the same machine with a cache: the reply is read (`Reads.reply`) the first time it
is needed and the payload the first time it is shown, then both are kept. Each activation is a
read program (`ReadsTo`), and the potential `pot` (reads still possible) drops by at least the
number of reads, so a whole execution reads at most `replyReads S + payloadReads S` cells.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.Lazy
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Shape.Encoding.PublicRun
open QromOT.BatchOTq
open scoped Classical

variable {P : Params} {S : Shape P}

/-! ### Which entry of the book an activation shows -/

/-- The entry of the book requested by a network activation. -/
inductive Ask (P : Params)
  | none
  | key
  | response
  | third (σ : P.Choice)
  | last (σ : P.Choice) (M : P.Pairs)

/-- The message showing a requested entry. -/
def answer (F : Book S) : Ask P → Option S.Message
  | .none => none
  | .key => some (.keys F.key)
  | .response => some (.response F.response)
  | .third σ => some (.correction (F.third σ))
  | .last σ M => some (.payload (F.last σ M))

def askS : Clock P → Ask P
  | .start .. | .keys .. => .none
  | .replied .. | .corrected .. => .response
  | .sent m b | .done m b => .last b m

def askR : Clock P → Ask P
  | .start .. => .none
  | .keys .. | .replied .. => .key
  | .corrected _ b | .sent _ b | .done _ b => .third b

def askEmit : Fin 2 → Clock P → Ask P
  | 1, .start .. => .key
  | 0, .keys .. => .response
  | 1, .replied _ (some b) => .third b
  | 0, .corrected (some m) b => .last b m
  | _, _ => .none

/-- The entry shown by a network activation (`notice`). -/
def ask (q : S.Schedule) (x : Clock P) : Ask P :=
  match q with
  | .read i => if i = 0 then askS x else askR x
  | .deliver i => askEmit i x
  | .inject .. => .none

/-- The clock after a network activation (as in `PublicRun.act`). -/
def tick (q : S.Schedule) (x : Clock P) : Clock P :=
  match q with
  | .deliver i => advance i x
  | _ => x

theorem notice_eq (F : Book S) (q : S.Schedule) (x : Clock P) :
    notice F q x = answer F (ask q x) := by
  rcases q with i | i | ⟨i, m⟩
  · fin_cases i <;> rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  · fin_cases i <;> rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  · rfl

theorem act_net (F : Book S) (q : S.Schedule) (x : Clock P) :
    PublicRun.act F (.inr (.inr q)) x = (.inr (answer F (ask q x)), tick q x) := by
  rw [← notice_eq]
  cases q <;> rfl

/-- A shown payload fixes the clock to the sent or delivered state of that choice and those
messages, before and after the activation. -/
theorem ask_last {q : S.Schedule} {x : Clock P} {σ : P.Choice} {M : P.Pairs}
    (h : ask q x = .last σ M) :
    (x = .sent M σ ∨ x = .done M σ ∨ x = .corrected (some M) σ) ∧
      (tick q x = .sent M σ ∨ tick q x = .done M σ) := by
  rcases q with i | i | ⟨i, m⟩
  · fin_cases i <;>
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp_all [ask, askEmit, tick, advance]
  · fin_cases i <;> rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp_all [ask, askS, askR, tick]
  · simp [ask] at h

/-- Once sent, the choice and the messages stay fixed. -/
theorem tick_keep {q : S.Schedule} {x : Clock P} {σ : P.Choice} {M : P.Pairs}
    (h : x = .sent M σ ∨ x = .done M σ) : tick q x = .sent M σ ∨ tick q x = .done M σ := by
  rcases h with rfl | rfl <;> rcases q with i | i | ⟨i, m⟩ <;>
    fin_cases i <;> simp [tick, advance]

theorem ask_sent {q : S.Schedule} {x : Clock P} {σ σ' : P.Choice} {M M' : P.Pairs}
    (hx : x = .sent M σ ∨ x = .done M σ) (h : ask q x = .last σ' M') : σ' = σ ∧ M' = M := by
  have := (ask_last h).1
  rcases hx with rfl | rfl <;> simp_all

theorem accept_keep (v : BatchState P) {x : Clock P} {σ : P.Choice} {M : P.Pairs}
    (h : x = .sent M σ ∨ x = .done M σ) : accept v x = .sent M σ ∨ accept v x = .done M σ := by
  rcases h with rfl | rfl <;> simp [accept]

/-! ### The lazy machine -/

variable (s : S.Sender) (k : S.First) (b : S.G → S.A) (v : P.OutSeed) (fake : Bool)

/-- The correction of the book for choice `σ` (it does not depend on the table). -/
def corr (δ : P.L) (σ : P.Choice) : Correction P :=
  (v, fun j => σ j + P.π (mix (P.outRow v j) (eff s.base (fun _ => δ) (bit b))))

theorem script_third (T : S.Table) (R : S.Response) (δ : P.L) :
    (script T s k b v R δ).third = corr s b v δ := rfl

/-- The cache: the reply with its offset, and the shown payload. -/
abbrev Cache (S : Shape P) := Option (S.Response × P.L) × Option (Payload P)

variable [LocalCodec S.codec]

/-- The reply, read only if it is not cached. -/
def getReply : Option (S.Response × P.L) → S.Code (S.Response × P.L)
  | some a => pure a
  | none => Reads.reply s k

/-- The shown choice and messages: all zero when the correction is faked. -/
def pick (σ : P.Choice) (M : P.Pairs) : P.Choice × P.Pairs := if fake then (0, 0) else (σ, M)

/-- Show a requested entry, reading the reply and the payload at most once. -/
def lazyAnswer : Ask P → Cache S → S.Code (Option S.Message × Cache S)
  | .none, c => pure (none, c)
  | .key, c => pure (some (.keys k), c)
  | .response, (c, p) => do
      let r ← getReply s k c
      pure (some (.response r.1), (some r, p))
  | .third σ, (c, p) => do
      let r ← getReply s k c
      pure (some (.correction (corr s b v r.2 (pick fake σ 0).1)), (some r, p))
  | .last _ _, (c, some y) => pure (some (.payload y), (c, some y))
  | .last σ M, (c, none) => do
      let r ← getReply s k c
      let y ← Reads.payload s (pick fake σ M).2 r.2 (corr s b v r.2 (pick fake σ M).1)
      pure (some (.payload y), (some r, some y))

/-- The lazy book machine, as read programs. -/
def lazyStep : (i : _) → Clock P × Cache S → S.Code (CR S i × (Clock P × Cache S))
  | .inl (j, u), (x, c) => let y := inputStep j u x.ideal; pure (y.1, (accept y.2 x, c))
  | .inr (.inl _), z => pure (.inl none, z)
  | .inr (.inr q), (x, c) => do
      let r ← lazyAnswer s k b v fake (ask q x) c
      pure (.inr r.1, (tick q x, r.2))

variable (S) in
/-- The reads the lazy machine may still make. -/
def pot (c : Cache S) : ℕ :=
  (if c.1.isNone then replyReads S else 0) + (if c.2.isNone then payloadReads S else 0)

/-! ### Read counts -/

omit [LocalCodec S.codec] in
/-- Sequencing that passes the postcondition of the first program to the second. -/
theorem _root_.QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.ReadsTo.bindPost {α β : Type}
    {post : α → Prop} {post' : β → Prop} {n m : ℕ} {p : S.Code α} {q : α → S.Code β}
    (hp : ReadsTo post n p) (hq : ∀ a, post a → ReadsTo post' m (q a)) :
    ReadsTo post' (n + m) (p >>= q) := by
  induction hp with
  | pure a h => exact .mono (Nat.le_add_left _ _) (hq a h)
  | mono le _ ih => exact .mono (Nat.add_le_add_right le m) ih
  | read x next _ ih =>
    rw [Nat.add_right_comm]
    exact .read x (fun v => next v >>= q) fun v => ih v

section Counts
open ReadsTo

theorem getReply_reads (c : Option (S.Response × P.L)) :
    ReadsTo (fun _ => True) (if c.isNone then replyReads S else 0) (getReply s k c) := by
  cases c with
  | none => exact reply_reads s k
  | some a => exact .pure a trivial

theorem lazyAnswer_reads (a : Ask P) (c : Cache S) :
    ∃ n, ReadsTo (fun r : Option S.Message × Cache S => n + pot S r.2 ≤ pot S c) n
      (lazyAnswer s k b v fake a c) := by
  rcases c with ⟨c, p⟩
  cases a with
  | none => exact ⟨0, .pure _ (by simp)⟩
  | key => exact ⟨0, .pure _ (by simp)⟩
  | response =>
    exact ⟨_, (getReply_reads s k c).bind (m := 0) fun _ =>
      .pure _ (by cases c <;> simp [pot])⟩
  | third σ =>
    exact ⟨_, (getReply_reads s k c).bind (m := 0) fun _ =>
      .pure _ (by cases c <;> simp [pot])⟩
  | last σ M =>
    cases p with
    | some y => exact ⟨0, .pure _ (by simp)⟩
    | none =>
      exact ⟨_, (getReply_reads s k c).bind fun _ =>
        (payload_reads _ _ _ _).bind (m := 0) fun _ => .pure _ (by cases c <;> simp [pot])⟩

theorem lazyStep_reads (i : _) (z : Clock P × Cache S) :
    ∃ n, ReadsTo (fun r : CR S i × (Clock P × Cache S) => n + pot S r.2.2 ≤ pot S z.2) n
      (lazyStep s k b v fake i z) := by
  rcases z with ⟨x, c⟩
  rcases i with ⟨j, u⟩ | _ | q
  · exact ⟨0, .pure _ (by simp)⟩
  · exact ⟨0, .pure _ (by simp)⟩
  · obtain ⟨n, h⟩ := lazyAnswer_reads s k b v fake (ask q x) c
    exact ⟨n, h.bindPost (m := 0) fun r hr => .pure _ hr⟩

end Counts

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.Lazy
