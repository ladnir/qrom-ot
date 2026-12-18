import QromOT.Grouped.Certified.Seeded.Reads

/-! # The read budget of the honest parties over an entire execution

Each honest activation runs one of five read programs (`Reads.reply`, `Reads.payload`,
`Reads.start`, `Reads.check`, `Reads.finish`), and each of them runs at most once per execution:
the sender replies only while `delta = none` and sets it, sends the payload only while
`sent = false` and sets it, and the receiver's phase only advances
`start → checking → waiting → done`. The potential `budget st` is the sum of the read counts of
the programs that may still run; every activation reads at most the drop in potential
(`network_step`), and no other call changes it (`party_budget`). An execution from the initial
memory therefore makes at most `honestReads S` classical table reads in total, however many
activations the caller makes.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib QromOT.BatchOT.Grouped.Shape QromOT.BatchOTq
open scoped Classical

variable {P : Params} (S : Shape P)

/-- Reads of `Reads.start`: three per group and the first digest. -/
def startReads : ℕ := 3 * Fintype.card S.G + 1
/-- Reads of `Reads.check`: five fixed cells, one pad per group, one tag per check. -/
def checkReads : ℕ := 5 + Fintype.card S.G + Fintype.card P.Check
/-- Reads of `Reads.finish`: one output mask per payload. -/
def finishReads (_ : Shape P) : ℕ := P.n
/-- Reads of `Reads.reply`: the body (shared key, matrices, two cells per branch key, one pad
per branch), five fixed cells, and two tags per check. -/
def replyReads : ℕ :=
  6 + Fintype.card S.G + 3 * (Fintype.card S.G * Fintype.card S.A) + 2 * Fintype.card P.Check
/-- Reads of `Reads.payload`: two output masks per payload. -/
def payloadReads (_ : Shape P) : ℕ := 2 * P.n

/-- **All classical table reads of both honest parties in one execution.** -/
def honestReads : ℕ :=
  replyReads S + payloadReads S + startReads S + checkReads S + finishReads S

/-- The reads still available to the receiver in a phase. -/
def phaseLeft : Phase P → ℕ
  | .start => startReads S + checkReads S + finishReads S
  | .checking _ => checkReads S + finishReads S
  | .waiting _ => finishReads S
  | .done _ => 0

/-- The reads still available to both honest parties. -/
def budget (st : S.Memory) : ℕ :=
  (if st.delta.isNone then replyReads S else 0) + (if st.sent then 0 else payloadReads S) +
    phaseLeft S st.phase

theorem budget_init (r : S.Receiver) (s : S.Sender) :
    budget S ({r, s} : S.Memory) = honestReads S := by
  simp only [budget, phaseLeft, honestReads, Option.isNone_none, ↓reduceIte, Bool.false_eq_true]
  omega

variable {S}

theorem party_budget (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (st : S.Memory) :
    budget S (party C i x st).2 = budget S st := by
  unfold party
  split_ifs <;> (repeat' split) <;> rfl

/-! ### Read counts of the five programs -/

section Counts
variable [LocalCodec S.codec]
open ReadsTo

omit [LocalCodec S.codec] in
theorem readPad_reads (i : S.G) (a : S.A) (v : Option P.L) :
    ReadsTo (fun _ => True) 1 (Reads.readPad (S := S) i a v) := by
  cases v with
  | none => exact .pure _ trivial
  | some s => exact (fetch _ _).bind (m := 0) fun _ => .pure _ trivial

omit [LocalCodec S.codec] in
theorem start_reads (r : S.Receiver) :
    ReadsTo (fun _ => True) (startReads S) (Reads.start r) := by
  refine .mono (le_of_eq (by simp only [startReads]; ring)) ((gather (m := 3) fun i =>
    (fetch _ _).bind fun _ => (fetch _ _).bind fun _ => (fetch _ _).bind (m := 0) fun _ =>
      .pure _ trivial).bind fun _ => (fetch _ _).bind (m := 0) fun _ => .pure _ trivial)

theorem check_reads (r : S.Receiver) (d : BitVec P.wb) (R : S.Response) :
    ReadsTo (fun _ => True) (checkReads S) (Reads.check r d R) := by
  refine .mono (le_of_eq (by simp only [checkReads]; ring)) ((fetch _ _).bind fun _ =>
    (fetch _ _).bind fun _ => (fetch _ _).bind fun _ => (fetch _ _).bind fun _ =>
    (fetch _ _).bind fun _ => (gather (m := 1) fun i =>
      (readPad_reads _ _ _).bind (m := 0) fun _ => .pure _ trivial).bind fun _ =>
    (gather (m := 1) fun _ => fetch _ _).bind (m := 0) fun _ => .pure _ trivial)

omit [LocalCodec S.codec] in
theorem finish_reads (r : S.Receiver) (σ : P.Choice) (x : P.Row → P.L) (Y : Payload P) :
    ReadsTo (fun _ => True) (finishReads S) (Reads.finish r σ x Y) := by
  refine .mono (le_of_eq (by simp [finishReads])) ((gather (m := 1) fun _ => fetch _ _).bind
    (m := 0) fun _ => .pure _ trivial)

theorem reply_reads (s : S.Sender) (k : S.First) :
    ReadsTo (fun _ => True) (replyReads S) (Reads.reply s k) := by
  refine .mono (le_of_eq (by simp only [replyReads, ZMod.card]; ring)) (((fetch _ _).bind
    fun _ => (gather (m := 1) fun _ => fetch _ _).bind fun _ =>
    (gather fun _ => gather (m := 2) fun _ => (fetch _ _).bind fun _ => (fetch _ _).bind (m := 0)
      fun _ => .pure _ trivial).bind fun _ =>
    (gather fun _ => gather (m := 1) fun _ => (readPad_reads _ _ _).bind (m := 0) fun _ =>
      .pure _ trivial).bind (m := 0) fun _ => .pure _ trivial).bind fun _ =>
    (fetch _ _).bind fun _ => (fetch _ _).bind fun _ => (fetch _ _).bind fun _ =>
    (fetch _ _).bind fun _ => (fetch _ _).bind fun _ =>
    (gather fun _ => gather (m := 1) fun _ => fetch _ _).bind (m := 0) fun _ => .pure _ trivial)

omit [LocalCodec S.codec] in
theorem payload_reads (s : S.Sender) (M : P.Pairs) (δ : P.L) (u : Correction P) :
    ReadsTo (fun _ => True) (payloadReads S) (Reads.payload s M δ u) := by
  refine .mono (le_of_eq (by simp only [payloadReads, ZMod.card, Fintype.card_fin]; ring))
    ((gather fun _ => gather (m := 1) fun _ => fetch _ _).bind (m := 0) fun _ => .pure _ trivial)

end Counts

/-! ### Every activation reads at most the drop in potential -/

section Steps
variable [LocalCodec S.codec]
open ReadsTo

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unreachableTactic false in
theorem sender_step (st : S.Memory) :
    ∃ n, ReadsTo (fun b : S.Step => n + budget S b.2 ≤ budget S st) n (senderStep st) := by
  rcases st with ⟨r, s, choice, pairs, phase, delta, sent, fS, fR⟩
  unfold senderStep
  rcases fR with _ | (k | R | u | Y) <;> rcases delta with _ | δ <;> cases sent <;>
    (try rcases pairs with _ | M) <;> (try dsimp only) <;>
    first
    | exact ⟨0, .pure _ (by simp)⟩
    | exact ⟨_, (reply_reads s k).bind (m := 0) fun _ =>
        .pure _ (by simp [budget] <;> omega)⟩
    | exact ⟨_, (payload_reads s M δ u).bind (m := 0) fun _ =>
        .pure _ (by simp [budget] <;> omega)⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unreachableTactic false in
theorem receiver_step (start : Bool) (st : S.Memory) :
    ∃ n, ReadsTo (fun b : S.Step => n + budget S b.2 ≤ budget S st) n
      (receiverStep start st) := by
  rcases st with ⟨r, s, choice, pairs, phase, delta, sent, fS, fR⟩
  unfold receiverStep
  rcases phase with _ | d | x | v <;> rcases fS with _ | (k | R | u | Y) <;>
    (try rcases choice with _ | σ) <;> (try cases start) <;> (try dsimp only) <;>
    first
    | exact ⟨0, .pure _ (by simp)⟩
    | exact ⟨_, (start_reads r).bind (m := 0) fun _ =>
        .pure _ (by simp [budget, phaseLeft] <;> omega)⟩
    | exact ⟨_, (check_reads r d R).bind (m := 0) fun o => by
        cases o <;> exact .pure _ (by simp [budget, phaseLeft] <;> omega)⟩
    | exact ⟨_, (finish_reads r σ x Y).bind (m := 0) fun _ =>
        .pure _ (by simp [budget, phaseLeft] <;> omega)⟩

/-- **The read budget of one network activation**, against the potential. -/
theorem network_step [∀ x, Nonempty (S.Value x)] (C : Finset (Fin 2)) (q : S.Schedule)
    (st : S.Memory) :
    ∃ n, n ≤ budget S st ∧
      ReadsTo (fun b : S.Step => n + budget S b.2 ≤ budget S st) n (network C q st) := by
  suffices h : ∃ n, ReadsTo (fun b : S.Step => n + budget S b.2 ≤ budget S st) n
      (network C q st) by
    obtain ⟨n, h⟩ := h
    obtain ⟨b, hb⟩ := h.exists_post
    exact ⟨n, by omega, h⟩
  cases q with
  | deliver i =>
    unfold network
    dsimp only
    split_ifs
    · exact ⟨0, .pure _ (by simp)⟩
    · exact sender_step st
    · exact receiver_step true st
  | read i => exact ⟨0, .pure _ (by simp)⟩
  | inject i m =>
    unfold network
    dsimp only
    split_ifs
    all_goals first
      | exact ⟨0, .pure _ (by simp only [Nat.zero_add]; exact le_rfl)⟩
      | (obtain ⟨n, h⟩ := receiver_step false {st with fromSender := some m}; exact ⟨n, h⟩)
      | (obtain ⟨n, h⟩ := sender_step {st with fromReceiver := some m}; exact ⟨n, h⟩)

end Steps

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
