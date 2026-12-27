import QromOT.Grouped.EightPartition
import QromOT.Grouped.Delayed
import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid
import QromOT.Grouped.SaltBound

/-! # Coherent access before disclosure

The two tables may differ on a disjoint family depending on the entire
public history. After disclosure all continuations agree pointwise.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

open scoped Classical BigOperators
section
variable {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

def count (W : Type) : ℕ ⊕ (QOp W ⊕ (Σ i : _, E.XL i ↪ W)) → ℕ
  | .inr (.inr ⟨.inr (_,.eval),_⟩) => 1
  | _ => 0

def patch {N : Type} (T : S.Book) (F : N → S.Book) (marks : N → Set S.Address)
    (disj : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n x, x ∉ marks n → F n x = T x) :
    Delayed.Patch N E.address.width E.width where
  before := E.answerAt sid T
  after n := E.answerAt sid (F n)
  cells n := {u | ∃ x ∈ marks n, E.address.dec u = some (sid,x)}
  unique := by
    intro n m h
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨x,hx,h₁⟩ ⟨y,hy,h₂⟩
    obtain rfl := (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).2
    exact Set.disjoint_left.mp (disj h) hx hy
  off := by
    intro rest n u hu
    unfold answerAt
    cases h : E.address.dec u with
    | none => rfl
    | some ix =>
      obtain ⟨i,x⟩ := ix
      by_cases hi : i = sid
      · subst i
        simp only [off n x (fun hx => hu ⟨x,hx,h⟩)]
      · simp [hi]

namespace Checkpoint
open scoped Classical BigOperators

variable
    (T : S.Book) {N : Type} [Fintype N] (U : N → S.Book)
     (marks : N → Set S.Address)
    (disj : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n x, x ∉ marks n → U n x = T x)
    (g : State Sid S.Value)

include disj off in
theorem energy :
    SumSqBound (fun n =>
      (xorGate (E.answerAt sid (U n) (g.answer E.answer E.address.dec)) :
        _root_.Matrix (Word E.Width) (Word E.Width) ℂ) -
      (xorGate (E.answerAt sid T (g.answer E.answer E.address.dec)) :
        _root_.Matrix (Word E.Width) (Word E.Width) ℂ)) 2 := by
  let p := E.patch sid T U marks disj off
  exact sum_norm_sq_xorGate_sub_le _ _ p.cells p.unique (p.off _)

end Checkpoint
end

variable {Sid W X N : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (early : X → Prop) (a : Action S X) (v w : X → S.Book)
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
    (V U : N → X → S.Book) where
  back : ∀ n i x, early (A n i x).2 → early x
  late : ∀ n x, ¬early x → V n x = U n x
  fixed : ∀ i x, early x →
    (∃ y, ∀ n, A n i x = y) ∨ ∀ n, ¬early (A n i x).2
  ref : X → S.Book
  common : ∀ x, early x → ∀ n, U n x = ref x
  marks : X → N → Set S.Address
  disj : ∀ x, early x → Pairwise (Function.onFun Disjoint (marks x))
  off : ∀ x, early x → ∀ n z, z ∉ marks x n → V n x z = ref x z

variable {early : X → Prop} [Fintype N] {A : N → Action S X}
    {V U : N → X → S.Book} (h : Unseen early A V U)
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
      exact congrArg (fun t : S.Book =>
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
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding

/-! # Applying the disjoint-query bound at either disclosure point -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable {N : Type} [Fintype N] [Nonempty N] {Q : ℕ}
  (hq : OracleComp.IsCostBounded (E.count W) Y Q)
  (f : N → Strategy S) (V U : N → Log S → S.Book)
  (T : Log S → S.Book) (early : Log S → Prop)
  (marks : Log S → N → Set S.Address)

include hq in
theorem clock_loss
    (back : ∀ x y, Progress x y → early y → early x)
    (post : ∀ n x, ¬early x → V n x = U n x)
    (fixed : ∀ x, early x → ∀ n m, outbox (f n) x.stage = outbox (f m) x.stage)
    (pre : ∀ x, early x → ∀ n, U n x = T x)
    (disj : ∀ x, early x → Pairwise (Function.onFun Disjoint (marks x)))
    (off : ∀ x, early x → ∀ n z, z ∉ marks x n → V n x z = T x z) :
    |(𝔼 n, score sid E Y ρ g (V n) (f n)) - (𝔼 n, score sid E Y ρ g (U n) (f n))| ≤
        Q * 2 / √(Fintype.card N) := by
  let a := fun n => action (f n)
  let h : Unseen early a V U := {
    back := fun n i x => back x _ (progresses (f n) i x)
    late := post
    fixed := by
      intro i x _
      by_cases h : ∃ n, early (a n i x).2
      · obtain ⟨m,hm⟩ := h
        exact .inl ⟨a m i x,fun n =>
          (step_eq _ _ _ _ (fixed _ hm m n)).symm⟩
      · exact .inr (not_exists.mp h)
    ref := T
    common := pre
    marks := marks
    disj := disj
    off := off }
  exact h.loss E sid Y g Ref hq ρ {}

include hq in
theorem key_loss (B : N → S.Book) (R : S.Book) (L : N → S.KeysMsg → S.Book)
    (cells : N → Set S.Address) (hd : Pairwise (Function.onFun Disjoint cells))
    (ho : ∀ n z, z ∉ cells n → B n z = R z) :
    |(𝔼 n, score sid E Y ρ g (switch (B n) (L n)) (f n)) -
     (𝔼 n, score sid E Y ρ g (switch R (L n)) (f n))| ≤ Q * 2 / √(Fintype.card N) := by
  apply clock_loss sid E Y ρ g hq f _ _ (fun _ => R) (fun x => keyOf x = none)
    (fun _ => cells)
  · exact fun _ _ hp hy => hp.keys.elim id (fun e => e.trans hy)
  · rintro n ⟨_|_|_,_⟩ hx <;> first | rfl | exact (hx rfl).elim
  · rintro ⟨_|_|_,_⟩ hx n m <;> first | rfl | cases hx
  · rintro ⟨_|_|_,_⟩ hx n <;> first | rfl | cases hx
  · exact fun _ _ => hd
  · rintro ⟨_|_|_,_⟩ hx <;> first | exact ho | cases hx

include hq in
theorem all_loss (r : Strategy S) (B : Log S → S.Book)
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (marks x)))
    (ho : ∀ x n z, z ∉ marks x n → V n x z = B x z) :
    |(𝔼 n, score sid E Y ρ g (V n) r) - score sid E Y ρ g B r| ≤
        Q * 2 / √(Fintype.card N) := by
  have h := clock_loss sid E Y ρ g hq (fun _ => r) V (fun _ => B) B (fun _ => True) marks
    (by simp) (by simp) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ => hd x) (fun x _ => ho x)
  rwa [expect_const univ_nonempty] at h

end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
