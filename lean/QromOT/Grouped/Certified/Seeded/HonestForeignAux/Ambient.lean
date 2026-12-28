import QromOT.Grouped.Certified.Seeded.ForeignAux.Local
import QromOT.Grouped.Trial

/-! # A compiled run at the ambient state is table-local in the foreign table

The both-honest book execution (`PublicRun.showBook`) runs the compiled program
`E.compile sid (fun _ => T) (PublicRun.act F) Y (.start none none) (Checkpoint.ambient sid B)`,
whose global state `ambient sid B = fresh sid B (fun a => B (sid, a))` carries the foreign table
`B` *and* its own row at `sid`. The compiled program never reads the session's own row of the
global state: evaluations at `sid` are answered from the view (`answerAt`), and programming does
not read the table. So:

* `answerAt_foreignEq`, `compile_foreignEq`: a compiled program depends on the global state only
  through its foreign rows and its cache (`ForeignEq`).
* `ambient_local`: as a function of `B`, the compiled program at `ambient sid B` is table-local in
  the foreign table with budget `Q`, the caller's public evaluations, for **any** view and honest
  machine that do not depend on `B` (`foreign_compile` at a fixed row).

No `E.allowed` hypothesis is needed: the program is already compiled.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open scoped Classical

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

/-- The answers of the session view over two global states agreeing away from the session. -/
theorem answerAt_foreignEq {g g' : GlobalState S Sid} (h : ForeignEq sid g g') (T : S.Table) :
    E.answerAt sid T (g.answer E.answer E.address.dec) =
      E.answerAt sid T (g'.answer E.answer E.address.dec) := by
  funext u
  unfold answerAt
  cases hu : E.address.dec u with
  | none =>
    simp only [ProgrammableRO.State.answer, CompressedOracle.typedTableAnswer, hu]
  | some a =>
    obtain ⟨t, x⟩ := a
    by_cases ht : t = sid
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte]
      rw [ProgrammableRO.State.answer_some _ _ hu, ProgrammableRO.State.answer_some _ _ hu]
      exact congrArg _ (congrFun (h t ht) x)

variable {W : Type}

/-- **A compiled program reads the global state only away from the session.** -/
theorem compile_foreignEq {X α : Type} (view : X → S.Table) (act : Action S X)
    (Y : E.CallerProgram W α) (x : X) {g g' : GlobalState S Sid} (h : ForeignEq sid g g') :
    E.compile sid view act Y x g = E.compile sid view act Y x g' := by
  induction Y using OracleComp.induction generalizing x g g' with
  | pure a => rfl
  | query_bind q next ih =>
    change E.compileWith sid view _ id (.liftBind q next) x g =
      E.compileWith sid view _ id (.liftBind q next) x g'
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact congrArg _ (funext fun a => ih a x h)
    · exact congrArg _ (funext fun a => ih a x h)
    · exact congrArg _ (funext fun a => ih a x h)
    · exact ih _ _ h
    · simp only [gate]
      rw [answerAt_foreignEq E sid h (view x)]
      exact congrArg _ (funext fun _ => ih () x h)
    · obtain ⟨h1, h2⟩ := h.write c ws
      rw [h1]
      exact ih _ x h2

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Wires W] (Ref : Type) [Fintype Ref]
  [DecidableEq Ref]

/-- **The compiled program at the ambient state is table-local in the foreign table**, with the
caller's public evaluations as the only queries. The view and the honest machine are fixed. -/
theorem ambient_local {X α : Type} (view : X → S.Table) (act : Action S X)
    (Y : E.CallerProgram W α) (x : X) {Q : ℕ} (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := fun p : Sid × S.Address => S.Value p.2) Ref Q
      (fun B => E.compile sid view act Y x (Checkpoint.ambient sid B)) := by
  let T₀ : S.Table := fun _ => Classical.ofNonempty
  have e : (fun B => E.compile sid view act Y x (Checkpoint.ambient sid B)) =
      fun B => E.compile sid view act Y x
        (stateOf sid T₀ Cslib.Crypto.Protocols.UC.ProgrammableRO.empty B) :=
    funext fun B => compile_foreignEq E sid view act Y x (foreign_fresh sid B _ T₀)
  rw [e]
  exact foreign_compile E sid Ref view act T₀ Y x _ h

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
