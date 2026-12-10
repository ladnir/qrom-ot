module

public import EchoOT.ReceiverMachine
public import EchoOT.ProofDomains
import all EchoOT.LocalUC
import all EchoOT.ReceiverMachine
import all EchoOT.Execution

/-!
# The split-echo simulator's native ideal ports

Reads use one session address. A proof write goes through the encoded programming
port. An ideal choice, release and poll use the ordinary encoded scheduler and party
ports. Only the mailbox reply enters each continuation.
-/
public section
namespace EchoOT.ReceiverMachine.Ports
open LocalUC
variable {K A V Pad : ℕ → Type} (L : ProofDomains.Family K A V Pad)
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
variable (n : ℕ) (I : Instance L.oracle) (pub : I.Public n)
abbrev Msg := (I.primitives n pub).Message
abbrev Live := Cursor L.oracle n (Ideal.State (Msg L n I pub))

/-- Decode an acknowledgement carrying a typed payload. A missing party output
is encoded as the empty word. -/
def response {α : Type} (codec : Codec α) : Mail → Option α
  | .reply (true :: w) => codec.decode w
  | _ => none

def readAt (s : Live L n I pub) := sideStep (I.ideal n {1} pub) s .invalid

def writeAt (a : L.oracle.Address n) (v : L.oracle.Value n a) (s : Live L n I pub) :=
  sideStep (I.ideal n {1} pub) s (.program ((I.program n).encode ⟨a,v⟩))

def chooseAt (b : Bool) (s : Live L n I pub) :=
  sideStep (I.ideal n {1} pub) s (.party 1 ((I.partyInput n pub).encode (.choose b)))

def pollAt (s : Live L n I pub) :=
  sideStep (I.ideal n {1} pub) s (.party 1 ((I.partyInput n pub).encode .poll))

def releaseAt (s : Live L n I pub) :=
  sideStep (I.ideal n {1} pub) s (.schedule (I.idealQuery.encode .release))

theorem readAt_eq (s : Live L n I pub) :
    readAt L n I pub s = {s with sideLeft := s.sideLeft - 1, mail := .reply []} := by rfl

theorem writeAt_eq (a : L.oracle.Address n) (v : L.oracle.Value n a) (s : Live L n I pub) :
    writeAt L n I pub a v s = {s with
      table := L.oracle.write n s.table a v
      sideLeft := s.sideLeft - 1, mail := .reply [true]} := by
  simp [writeAt, sideStep, Instance.ideal, Codec.decode_encode, acknowledge]

private theorem party_step (s : Live L n I pub) (cmd : Ideal.Input (Msg L n I pub)) :
    let step := Ideal.inputStep 1 cmd s.endpoint
    let t := sideStep (I.ideal n {1} pub) s (.party 1 ((I.partyInput n pub).encode cmd))
    t.endpoint = step.2 ∧ response (I.partyOutput n pub) t.mail = step.1 ∧ t.table = s.table := by
  generalize h : Ideal.inputStep 1 cmd s.endpoint = r
  obtain ⟨o,j⟩ := r
  cases o <;> simp [sideStep, Instance.ideal, routeWord, call, Execution.ideal, Execution.route,
    Codec.decode_encode, acknowledge, encodeReply, response, h]

private theorem release_step (s : Live L n I pub) :
    let step := Ideal.scheduleStep .release s.endpoint
    let t := releaseAt L n I pub s
    t.endpoint = step.2 ∧ response I.idealReply t.mail = some step.1 ∧ t.table = s.table := by
  generalize h : Ideal.scheduleStep .release s.endpoint = r
  obtain ⟨o,j⟩ := r
  simp [releaseAt, sideStep, Instance.ideal, call, Execution.ideal, Execution.route,
    Codec.decode_encode, acknowledge, encodeReply, response, h]

theorem proof_write_tables [DecidableEq (A n)] (H : L.oracle.Table n) (a : A n) (v : V n) :
    L.tables n (L.oracle.write n H (L.proofAddress n a) ((L.proofAnswer n a).symm v)) =
      ((L.tables n H).1, Function.update (L.tables n H).2 a v) := by
  apply Prod.ext
  · exact L.proof_write_preserves_mr n H a _
  · funext j
    simp only [L.proof_table_apply]
    by_cases eq : j = a
    · subst j; simp
    · have ne : L.proofAddress n j ≠ L.proofAddress n a := fun h =>
        eq (Sum.inl.inj (Sum.inr.inj ((L n).label.symm.injective h)))
      rw [Oracle.write_other _ _ _ _ _ ne, Function.update_of_ne eq, ← L.proof_table_apply]

def runProof {X : Type} (s : Live L n I pub) : ProofInterface.Action (A n) (V n) true X →
    X × Live L n I pub
  | .done x => (x,s)
  | .read a next => runProof (readAt L n I pub s)
      (next (L.proofAnswer n a (s.table (L.proofAddress n a))))
  | .program _ a v next => runProof
      (writeAt L n I pub (L.proofAddress n a) ((L.proofAnswer n a).symm v) s) next

theorem runProof_projects [DecidableEq (A n)] {X : Type} (s : Live L n I pub)
    (p : ProofInterface.Action (A n) (V n) true X) :
    let (x,t) := runProof L n I pub s p
    (x,L.tables n t.table) = ProofInterface.Tables.run (L.tables n s.table) p ∧ t.endpoint = s.endpoint := by
  induction p generalizing s with
  | done => exact ⟨rfl,rfl⟩
  | read a next ih =>
    simp only [runProof, ProofInterface.Tables.run, ProofInterface.Action.run]
    rw [← L.proof_table_apply]
    exact ih _ (readAt L n I pub s)
  | program _ a v next ih =>
    simp only [runProof]
    have h := ih (writeAt L n I pub (L.proofAddress n a) ((L.proofAnswer n a).symm v) s)
    rw [writeAt_eq, proof_write_tables] at h
    rw [writeAt_eq]
    dsimp only at h
    exact h

def run {X : Type} (s : Live L n I pub) :
    Program (K n) (A n) (V n) (Msg L n I pub) X → X × Live L n I pub
  | .done x => (x,s)
  | .mr k next => run (readAt L n I pub s) (next (L.mrAnswer n k (s.table (L.mrAddress n k))))
  | .proof act next => let (z,t) := runProof L n I pub s act; run t (next z)
  | .choose b next => run (chooseAt L n I pub b s) next
  | .release next => let t := releaseAt L n I pub s
                     run t (next ((response I.idealReply t.mail).getD .waiting))
  | .poll next => let t := pollAt L n I pub s
                  run t (next (response (I.partyOutput n pub) t.mail))

theorem run_projects [DecidableEq (A n)] {X : Type} (s : Live L n I pub)
    (p : Program (K n) (A n) (V n) (Msg L n I pub) X) :
    let (x,t) := run L n I pub s p
    (x,L.tables n t.table,t.endpoint) = p.run (L.tables n s.table) s.endpoint := by
  induction p generalizing s with
  | done => rfl
  | mr k next ih =>
    simp only [run, Program.run]
    rw [← L.mr_table_apply]
    exact ih _ (readAt L n I pub s)
  | proof act next ih =>
    simp only [run, Program.run]
    generalize hg : runProof L n I pub s act = pair
    obtain ⟨z,t⟩ := pair
    have hp := runProof_projects L n I pub s act
    rw [hg] at hp
    rw [← hp.1, ← hp.2]
    exact ih z t
  | choose b next ih =>
    have h := party_step L n I pub s (.choose b)
    simpa only [run, Program.run, chooseAt, h.1, h.2.2] using ih (chooseAt L n I pub b s)
  | release next ih =>
    have h := release_step L n I pub s
    simp only [run, Program.run, h.2.1, Option.getD_some]
    simpa only [h.1, h.2.2] using ih _ (releaseAt L n I pub s)
  | poll next ih =>
    have h := party_step L n I pub s .poll
    simp only [run, Program.run, pollAt, h.2.1]
    simpa only [pollAt, h.1, h.2.2] using ih _ (pollAt L n I pub s)

end EchoOT.ReceiverMachine.Ports
