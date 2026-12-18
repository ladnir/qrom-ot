import QromOT.Grouped.Experiments
import QromOT.Grouped.Authority
import QromOT.Grouped.KeyEnds

/-! # Sampling the active slice independently of all foreign sessions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 2400

abbrev Base {P : Params} (S : Shape P) (Sid : Type) := (p : Sid × S.Address) → S.Value p.2

variable {P : Params} {S : Shape P} {Sid α : Type} [DecidableEq Sid]
  (sid : Sid) (b : Base S Sid) (T : S.Table)

def patchBase : Base S Sid := fun p => if p.1 = sid then T p.2 else b p

def exchangeBase : Equiv.Perm (Base S Sid × S.Table) :=
  (show Function.Involutive (fun x : Base S Sid × S.Table =>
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

theorem foreign_fresh (U : S.Table) : ForeignEq sid (fresh sid b T) (fresh sid b U) := by
  intro t ht
  funext x
  change (if t = sid then T x else b (t,x)) = (if t = sid then U x else b (t,x))
  rw [ite_eq_right ht,ite_eq_right ht]

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] (E : S.Encoding Sid)

theorem setup_law (f : State Sid S.Value → PMF α) :
    (E.setup 0).init.eval.bind f =
      (𝒰 (Base S Sid)).bind fun B => (𝒰 S.Table).bind fun U => f (fresh sid B U) := by
  change ((fun B : Base S Sid => (⟨B,ProgrammableRO.empty⟩ : State Sid S.Value)) <$>
    ProbComp.uniform _).eval.bind f = _
  rw [ProbComp.eval_map,ProbComp.eval_uniform,PMF.bind_map]
  have h := uniformOfFintype_bind_bijective (exchangeBase (S := S) sid).bijective
    (k := fun x => f ⟨x.1,ProgrammableRO.empty⟩) (fun _ => rfl)
  simpa only [uniform_prod_bind,exchangeBase,Function.Involutive.toPerm,Equiv.coe_fn_mk,
    PMF.bind_const,fresh,Function.comp_def] using h.symm

end QromOT.BatchOT.Grouped.Shape.Encoding
