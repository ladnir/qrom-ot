import QromOT.Grouped.EightDigest
import QromOT.Common.PMF
/-! # Sampling the active slice independently of all foreign sessions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000

abbrev Base (S : Suite) (Sid : Type) := (p : Sid × S.Address) → S.Value p.2

variable {S : Suite} {Sid α : Type} [DecidableEq Sid]
  (sid : Sid) (b : Base S Sid) (T : S.Book)

def patchBase : Base S Sid := fun p => if p.1 = sid then T p.2 else b p

def exchangeBase : Equiv.Perm (Base S Sid × S.Book) :=
  (show Function.Involutive (fun x : Base S Sid × S.Book =>
      (patchBase sid x.1 x.2,fun a => x.1 (sid,a))) by
    rintro ⟨g,U⟩
    refine Prod.ext ?_ ?_
    · funext ⟨t,x⟩
      by_cases h : t = sid
      · subst t; simp [patchBase]
      · simp [patchBase,h]
    · funext x; simp [patchBase]).toPerm

def fresh : State Sid S.Value := ⟨patchBase sid b T,ProgrammableRO.empty⟩

theorem local_fresh : localTable sid (fresh sid b T) = T := by
  funext x
  change (if sid = sid then T x else b (sid,x)) = _
  exact ite_eq_left rfl

theorem foreign_fresh (U : S.Book) : ForeignEq sid (fresh sid b T) (fresh sid b U) := by
  intro t ht
  funext x
  change (if t = sid then T x else b (t,x)) = (if t = sid then U x else b (t,x))
  rw [ite_eq_right ht,ite_eq_right ht]

variable [Fintype Sid] (E : S.Encoding Sid)

theorem setup_law (f : State Sid S.Value → PMF α) :
    (E.setup 0).init.eval.bind f =
      (𝒰 (Base S Sid)).bind fun B => (𝒰 S.Book).bind fun U => f (fresh sid B U) := by
  change ((fun B : Base S Sid => (⟨B,ProgrammableRO.empty⟩ : State Sid S.Value)) <$>
    ProbComp.uniform _).eval.bind f = _
  rw [ProbComp.eval_map,ProbComp.eval_uniform,PMF.bind_map]
  have h := uniformOfFintype_bind_bijective (exchangeBase (S := S) sid).bijective
    (k := fun x => f ⟨x.1,ProgrammableRO.empty⟩) (fun _ => rfl)
  simpa only [uniform_prod_bind,exchangeBase,Function.Involutive.toPerm,Equiv.coe_fn_mk,
    PMF.bind_const,fresh,Function.comp_def] using h.symm

open Cslib.Quantum
open Cslib.Crypto.Protocols.UC.Quantum

variable {g g' : State Sid S.Value} {W X : Type}

omit [Fintype Sid] in
theorem gate_eq (h : ForeignEq sid g g') (e : Fin E.Width ↪ W) :
    E.gate sid W e T g = E.gate sid W e T g' := by
  have ha : E.answerAt sid T (g.answer E.answer E.address.dec) =
      E.answerAt sid T (g'.answer E.answer E.address.dec) := by
    conv => lhs; rw [← h.response E]
    funext u
    unfold answerAt
    cases E.address.dec u with
    | none => rfl
    | some ix => obtain ⟨t,x⟩ := ix; by_cases he : t = sid <;> simp [he]
  unfold gate
  rw [ha]

omit [Fintype Sid] in
theorem compile_foreign (v : X → S.Book) (a : Action S X) (Y : E.CallerProgram W Bool)
    (h : ForeignEq sid g g') (x : X) :
    E.compile sid v a Y x g = E.compile sid v a Y x g' := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g g' with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg _ (funext fun b => ih b h x)
    · exact congrArg _ (funext fun b => ih b h x)
    · exact ih _ h _
    · erw [gate_eq sid (v x) E h e]
      exact congrArg _ (funext fun _ => ih () h x)
    · obtain ⟨he,hg⟩ := h.write c ws
      rw [he]
      exact ih _ hg _

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
