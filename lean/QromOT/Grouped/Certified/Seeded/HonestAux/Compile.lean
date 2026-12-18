import QromOT.Grouped.Certified.Seeded.Compile

/-! # Two generic facts about compiled transcripts

* `compile_congr`: two honest machines that answer every call alike, under a relation between
  their states preserved by every call, give the same compiled program.
* `compile_reads`: if every honest activation is a read program (`ReadsTo`) that reads at most the
  drop of a potential `pot`, the compiled program at a pointwise image `Wt T` of the table is
  table-local in `T`, with budget the caller's evaluations plus the initial potential.
  (`compile_local` is the instance for the plain model, whose activations are `network`.)
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open Cslib.Quantum.PurifiedOracle
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open scoped Classical

variable {P : Params} {S : Shape P}
variable {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
variable {W Ref α X X' : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- The result of a read program followed by a continuation. -/
theorem val_bind {β : Type} (T : S.Table) (p : S.Code α) (f : α → S.Code β) :
    val T (p >>= f) = val T (f (val T p)) := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind q next ih =>
    rcases q with n | x
    · exact ih 0
    · exact ih (T x)

omit [Wires W] in
/-- **Simulation**: related machines give the same compiled program. -/
theorem compile_congr (T : S.Table) {act : Action S X} {act' : Action S X'}
    (R : X → X' → Prop)
    (h : ∀ i x x', R x x' → (act' i x').1 = (act i x).1 ∧ R (act i x).2 (act' i x').2)
    (Y : E.CallerProgram W α) (x : X) (x' : X') (hx : R x x') (g : GlobalState S Sid) :
    E.compile sid (fun _ => T) act Y x g = E.compile sid (fun _ => T) act' Y x' g := by
  induction Y using OracleComp.induction generalizing x x' g with
  | pure a => rfl
  | query_bind q next ih =>
    change E.compileWith sid _ _ id (.liftBind q next) x g =
      E.compileWith sid _ _ id (.liftBind q next) x' g
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact congrArg _ (funext fun a => ih a x x' hx g)
    · exact congrArg _ (funext fun a => ih a x x' hx g)
    · exact congrArg _ (funext fun a => ih a x x' hx g)
    · obtain ⟨h1, h2⟩ := h i x x' hx
      rw [h1]
      exact ih _ _ _ h2 g
    · exact congrArg _ (funext fun a => ih a x x' hx g)
    · exact ih _ x x' hx _

variable [∀ x, Nonempty (S.Value x)] {Wt : S.Table → S.Table}

/-- **A machine of read programs is table-local**, against its potential. -/
theorem compile_reads (hW : Pointwise Wt) (step : (i : _) → X → S.Code (CR S i × X))
    (pot : X → ℕ)
    (hstep : ∀ i x, ∃ n, ReadsTo (fun r : CR S i × X => n + pot r.2 ≤ pot x) n (step i x))
    (Y : E.CallerProgram W α) (x : X) (g : GlobalState S Sid) {Q : ℕ}
    (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := S.Value) Ref (Q + pot x)
      (fun T => E.compile sid (fun _ => Wt T) (fun i x => val (Wt T) (step i x)) Y x g) := by
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .pure a
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W α) _ at h
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change TableLocal _ _ (fun T => E.compileWith sid (fun _ => Wt T)
      (fun i _ x _ => .inl (val (Wt T) (step i x))) id (.liftBind q next) x g)
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ (fun a => ih a _ _ (hcont a))
    · exact .same e u _ (ih () _ _ (hcont ()))
    · exact .measure e _ (fun a => ih a _ _ (hcont a))
    · obtain ⟨n, hn⟩ := hstep i x
      obtain ⟨r, hr⟩ := hn.exists_post
      exact .mono (by omega) (code_local hW hn (q := Q + (pot x - n))
        (K := fun r T => E.compileWith sid (fun _ => Wt T)
          (fun i _ x _ => .inl (val (Wt T) (step i x))) id (next r.1) r.2 g)
        fun r hr => (ih r.1 r.2 g (hcont _)).mono (by omega))
    · change 1 ≤ Q at hle
      refine .mono (by omega : Q - 1 + pot x + 1 ≤ Q + pot x) ?_
      refine .query e (fun H => xorGate (E.answerAt sid (Wt H)
        (g.answer E.answer E.address.dec))) _
        (isLocalKraus_placedGate Ref e (local_eval E sid some (fun H (_ : X) => Wt H)
          (fun _ a H H' h => hW H H' a (h a rfl)) x g)) _ (ih () x g (hcont ()))
    · exact ih _ x _ (hcont _)

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
