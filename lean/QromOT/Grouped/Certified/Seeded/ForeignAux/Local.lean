import QromOT.Grouped.Certified.Seeded.Sender

/-! # The plain execution is table-local in the foreign table

The global state of the sender test is `fresh sid B T = ⟨patchBase sid B T, empty⟩`: the foreign
table `B : Base S Sid` everywhere except in the session `sid`, where the local table `T` stands.

* Programming requests (`State.program`) read and write only the cache of overwrites; the reply
  (acceptance) does not depend on `B` (`program_stateOf`).
* The honest transitions of the compiled run (`E.compile sid view act`) never see the global
  state.
* Every public evaluation applies `xorGate (E.answerAt sid T (g.answer …))`, a local Kraus family
  in `B` for the address projection `foreignCell`: an address word decoding to a foreign cell
  `(t, x)`, `t ≠ sid`, reads `B (t, x)` (or an overwrite, which reads nothing); every other word
  reads nothing from `B` (`foreign_eval`).

Hence `foreign_compile`: as a function of `B`, the compiled run is table-local with budget `Q`,
the number of public evaluations of the caller. The honest parties contribute no foreign reads.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open Cslib.Quantum.PurifiedOracle
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open scoped Classical

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

/-- The classical cache of a programmable oracle state. -/
abbrev Cache (S : Shape P) (Sid : Type) :=
  Cslib.Crypto.Protocols.UC.ProgrammableRO.State Sid S.Value

/-- The foreign cell read by an evaluation at the address word `u`: none for invalid words and
for the cells of the session `sid` itself. -/
def foreignCell (u : Fin E.address.width → Bool) : Option (Sid × S.Address) :=
  match E.address.dec u with
  | some (t, x) => if t = sid then none else some (t, x)
  | none => none

/-- The global state with the foreign table `B`, the session's row `T` and the cache `w`. -/
def stateOf (T : S.Table) (w : Cache S Sid) (B : Base S Sid) : GlobalState S Sid :=
  ⟨patchBase sid B T, w⟩

theorem fresh_eq (B : Base S Sid) (T : S.Table) :
    fresh sid B T = stateOf sid T Cslib.Crypto.Protocols.UC.ProgrammableRO.empty B := rfl

/-- Programming changes the cache only, and its reply does not read the table. -/
theorem program_stateOf (T : S.Table) (w : Cache S Sid) (B : Base S Sid)
    (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Position Sid 2)) (ws : Writes S.Value) :
    (stateOf sid T w B).program c ws =
      ((Cslib.Crypto.Protocols.UC.ProgrammableRO.program c ws w).1,
        stateOf sid T (Cslib.Crypto.Protocols.UC.ProgrammableRO.program c ws w).2 B) := rfl

variable [Fintype Sid]

/-- **A public evaluation is a local query in the foreign table.** -/
theorem foreign_eval (T T₀ : S.Table) (w : Cache S Sid) :
    IsLocalKraus (V := fun p : Sid × S.Address => S.Value p.2) (fun (_ : Unit) B =>
      (xorGate (E.answerAt sid T ((stateOf sid T₀ w B).answer E.answer E.address.dec)) :
        Matrix (Fin E.Width → Bool) (Fin E.Width → Bool) ℂ))
      (addrProj (b := E.width) (foreignCell E sid)) := by
  refine isLocalKraus_xorGate _ _ ?_
  intro u B B' h
  unfold foreignCell at h
  unfold answerAt
  cases hu : E.address.dec u with
  | none =>
    simp only [ProgrammableRO.State.answer, CompressedOracle.typedTableAnswer, hu]
  | some a =>
    obtain ⟨t, a⟩ := a
    by_cases he : t = sid
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      rw [ProgrammableRO.State.answer_some _ _ hu, ProgrammableRO.State.answer_some _ _ hu]
      have hb := h (t, a) (by simp only [hu, he, ↓reduceIte])
      simp only [ProgrammableRO.State.lookup, stateOf, patchBase, he, ↓reduceIte, hb]

variable {W : Type} [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- **The compiled run is table-local in the foreign table**, with the caller's public
evaluations as the only queries. The view, the honest transitions and the session's own row are
arbitrary and fixed. -/
theorem foreign_compile {X α : Type} (view : X → S.Table) (act : Action S X) (T₀ : S.Table)
    (Y : E.CallerProgram W α) (x : X) (w : Cache S Sid) {Q : ℕ}
    (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := fun p : Sid × S.Address => S.Value p.2) Ref Q
      (fun B => E.compile sid view act Y x (stateOf sid T₀ w B)) := by
  induction Y using OracleComp.induction generalizing x w Q with
  | pure a => exact .pure a
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W α) _ at h
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change TableLocal _ _ (fun B => E.compileWith sid view
      (fun i _ x _ => .inl (act i x)) id (.liftBind q next) x (stateOf sid T₀ w B))
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ (fun a => ih a _ _ (hcont a))
    · exact .same e u _ (ih () _ _ (hcont ()))
    · exact .measure e _ (fun a => ih a _ _ (hcont a))
    · exact ih _ _ w (hcont _)
    · change 1 ≤ Q at hle
      refine .mono (Nat.sub_add_cancel hle).le ?_
      refine .query e (fun B => xorGate (E.answerAt sid (view x)
        ((stateOf sid T₀ w B).answer E.answer E.address.dec))) _
        (isLocalKraus_placedGate Ref e (foreign_eval E sid (view x) T₀ w)) _
        (ih () x w (hcont ()))
    · simp only [program_stateOf]
      exact ih _ x _ (hcont _)

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
