import QromOT.Grouped.Unseen

/-! # Applying the disjoint-query bound at either disclosure point -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable {N : Type} [Fintype N] [Nonempty N] {Q : ℕ}
  (hq : OracleComp.IsCostBounded (E.count W) Y Q)
  (f : N → Strategy S) (V U : N → Log S → S.Table)
  (T : Log S → S.Table) (early : Log S → Prop)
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
theorem key_loss (B : N → S.Table) (R : S.Table) (L : N → S.First → S.Table)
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
theorem all_loss (r : Strategy S) (B : Log S → S.Table)
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (marks x)))
    (ho : ∀ x n z, z ∉ marks x n → V n x z = B x z) :
    |(𝔼 n, score sid E Y ρ g (V n) r) - score sid E Y ρ g B r| ≤
        Q * 2 / √(Fintype.card N) := by
  have h := clock_loss sid E Y ρ g hq (fun _ => r) V (fun _ => B) B (fun _ => True) marks
    (by simp) (by simp) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ => hd x) (fun x _ => ho x)
  rwa [expect_const univ_nonempty] at h

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
