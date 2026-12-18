import QromOT.Grouped.DisclosureClock

/-! # Query loss of moving the write to the actual scheduled activation -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open scoped Classical BigOperators
open PadSwap (Word)
variable {Sid W : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (T : S.Table) {N : Type} [Fintype N] (U : N → S.Table) (k : N → S.First)
    (f : N → Rule S) (marks : N → Set S.Address)
    (disj : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n x, x ∉ marks n → U n x = T x)
    (Y : E.CallerProgram W Bool) (g : State Sid S.Value)

include disj off in
theorem energy :
    SumSqBound (fun n =>
      (xorGate (E.answerAt sid (U n) (g.answer E.answer E.address.dec)) :
        Matrix (Word E.Width) (Word E.Width) ℂ) -
      (xorGate (E.answerAt sid T (g.answer E.answer E.address.dec)) :
        Matrix (Word E.Width) (Word E.Width) ℂ)) 2 := by
  let p := E.patch sid T U marks disj off
  exact sum_norm_sq_xorGate_sub_le _ _ p.cells p.unique (p.off _)

variable [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
include disj off in
theorem scheduled {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (x : Trace S) :
    GatesDifferUntil Ref 2 Q
      (fun n => E.compile sid (fun _ => U n) (step (k n) (f n)) Y x g)
      (fun n => E.compile sid (scene T (U n)) (step (k n) (f n)) Y x g) := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .done fun _ => rfl
  | query_bind q next ih =>
    by_cases hx : live x = true
    · exact .done fun n => late E sid T (U n) (k n) (f n) _ x g hx
    have ht : ∀ n, scene T (U n) x = T := by
      cases x with
      | inr => exact (hx rfl).elim
      | inl m => exact fun _ => ite_eq_right (show ¬m.started = true from hx)
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W Bool) _ at hq
    obtain ⟨hle,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    change GatesDifferUntil Ref 2 Q (fun n => E.compileWith _ _ _ _ (.liftBind q next) x g)
      (fun n => E.compileWith _ _ _ _ (.liftBind q next) x g)
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ _ (fun a => ih a _ (hcont a) _)
    · exact .same e u _ _ (ih () _ (hcont ()) _)
    · exact .measure e _ _ (fun a => ih a _ (hcont a) _)
    · rcases fixed i x (Bool.eq_false_iff.mpr hx) with ⟨y,hy⟩|hy
      · simp only [hy]
        exact ih y.1 g (hcont y.1) y.2
      · exact .done fun n => late E sid T (U n) (k n) (f n)
          (next (step (k n) (f n) i x).1) _ g (hy _ _)
    · change 1 ≤ Q at hle
      simp only [gate]
      refine .mono (Nat.sub_add_cancel hle).le ?_
      let rest := g.answer E.answer E.address.dec
      have law := GatesDifferUntil.query (q := Q-1) (Ref := Ref) e
        (fun n => xorGate (E.answerAt sid (U n) rest)) (xorGate (E.answerAt sid T rest))
        (fun n _ => E.compile sid (fun _ => U n) (step (k n) (f n)) (next ()) x g)
        (fun n _ => E.compile sid (scene T (U n)) (step (k n) (f n)) (next ()) x g)
        (sum_norm_sq_place_sub_kronecker_le
          (energy E sid T U marks disj off g) (e.trans Wires.equiv.toEmbedding) Ref)
        (ih () g (hcont ()) x)
      refine Eq.mp ?_ law
      congr 1
      funext n
      exact congrArg (fun V : S.Table =>
        (PFunctor.FreeM.liftBind (.inr (.inl (E.gate sid W e V g))) fun _ =>
          E.compile sid (scene T (U n)) (step (k n) (f n)) (next ()) x g :
            ProbOracleComp (ClosedPorts W) Bool)) (ht n).symm
    · exact ih _ _ (hcont _) _

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
