import QromOT.Grouped.Summand
import QromOT.Grouped.WriteLoss

/-! # Coherent access before disclosure

The two tables may differ on a disjoint family depending on the entire
public history. After disclosure all continuations agree pointwise.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open scoped Classical BigOperators
variable {Sid W X N : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (early : X → Prop) (a : Action S X) (v w : X → S.Table)
    (back : ∀ i x, early (a i x).2 → early x)
    (late : ∀ x, ¬early x → v x = w x)
include back late in
theorem after_disclosure (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid)
    (hx : ¬early x) : E.compile sid v a Y x g = E.compile sid w a Y x g := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg _ (funext fun b => ih b _ _ hx)
    · exact congrArg _ (funext fun b => ih b _ _ hx)
    · exact ih _ _ _ (fun h => hx (back i x h))
    · rw [late x hx]
      exact congrArg _ (funext fun _ => ih () _ _ hx)
    · exact ih _ _ _ hx

structure Unseen (early : X → Prop) (A : N → Action S X)
    (V U : N → X → S.Table) where
  back : ∀ n i x, early (A n i x).2 → early x
  late : ∀ n x, ¬early x → V n x = U n x
  fixed : ∀ i x, early x →
    (∃ y, ∀ n, A n i x = y) ∨ ∀ n, ¬early (A n i x).2
  ref : X → S.Table
  common : ∀ x, early x → ∀ n, U n x = ref x
  marks : X → N → Set S.Address
  disj : ∀ x, early x → Pairwise (Function.onFun Disjoint (marks x))
  off : ∀ x, early x → ∀ n z, z ∉ marks x n → V n x z = ref x z

variable {early : X → Prop} [Fintype N] {A : N → Action S X}
    {V U : N → X → S.Table} (h : Unseen early A V U)
    (Y : E.CallerProgram W Bool) (g : GlobalState S Sid)
    [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
include h hq in
theorem Unseen.gates (x : X) :
    GatesDifferUntil Ref 2 Q
      (fun n => E.compile sid (V n) (A n) Y x g)
      (fun n => E.compile sid (U n) (A n) Y x g) := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .done fun _ => rfl
  | query_bind q next ih =>
    by_cases hx : early x
    case neg => exact .done fun n =>
      after_disclosure E sid early (A n) (V n) (U n) (h.back n) (h.late n) _ x g hx
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W Bool) _ at hq
    obtain ⟨hle,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    change GatesDifferUntil Ref 2 Q (fun n => E.compileWith _ _ _ _ (.liftBind q next) x g)
      (fun n => E.compileWith _ _ _ _ (.liftBind q next) x g)
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ _ (fun b => ih b _ (hcont b) _)
    · exact .same e u _ _ (ih () _ (hcont ()) _)
    · exact .measure e _ _ (fun b => ih b _ (hcont b) _)
    · rcases h.fixed i x hx with ⟨y,hy⟩|hy
      · simp only [hy]
        exact ih y.1 g (hcont y.1) y.2
      · exact .done fun n => after_disclosure E sid early (A n) (V n) (U n)
          (h.back n) (h.late n) (next (A n i x).1) _ g (hy n)
    · change 1 ≤ Q at hle
      simp only [gate]
      refine .mono (Nat.sub_add_cancel hle).le ?_
      let rest := g.answer E.answer E.address.dec
      have law := GatesDifferUntil.query (q := Q-1) (Ref := Ref) e
        (fun n => xorGate (E.answerAt sid (V n x) rest)) (xorGate (E.answerAt sid (h.ref x) rest))
        (fun n _ => E.compile sid (V n) (A n) (next ()) x g)
        (fun n _ => E.compile sid (U n) (A n) (next ()) x g)
        (sum_norm_sq_place_sub_kronecker_le
          (Checkpoint.energy E sid (h.ref x) (fun n => V n x) (h.marks x)
            (h.disj x hx) (h.off x hx) g) (e.trans Wires.equiv.toEmbedding) Ref)
        (ih () g (hcont ()) x)
      refine Eq.mp ?_ law
      congr 1
      funext n
      exact congrArg (fun t : S.Table =>
        (PFunctor.FreeM.liftBind (.inr (.inl (E.gate sid W e t g))) fun _ =>
          E.compile sid (U n) (A n) (next ()) x g : ProbOracleComp (ClosedPorts W) Bool))
          (h.common x hx n).symm
    · exact ih _ _ (hcont _) _

include h hq in
theorem Unseen.loss [Nonempty N] (ρ : Device W Ref) (x : X) :
    |(𝔼 n, (closed (E.compile sid (V n) (A n) Y x g) ρ true).toReal) -
     (𝔼 n, (closed (E.compile sid (U n) (A n) Y x g) ρ true).toReal)| ≤
        Q * 2 / √(Fintype.card N) := by
  have b := (h.gates E sid Y g Ref hq x).abs_mean_le (by norm_num) {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton, sub_div, ← Fintype.expect_eq_sum_div_card] at b
  exact b
end QromOT.BatchOT.Grouped.Shape.Encoding
