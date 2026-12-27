import QromOT.Grouped.EightKeyLive
import QromOT.Grouped.EightTrial
/-! # Adaptive inputs in public transcripts

Only the first accepted inputs affect the transcript. We partition at
termination and reindex the remaining coins separately on each summand.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

def act (F : Script S) : Action S (Clock S)
  | .inl (j,v),x => let y := inputStep j v x.ideal; (y.1,accept y.2 x)
  | .inr (.inl _),x => (.inl none,x)
  | .inr (.inr q),x => (.inr (notice F q x),next q x)

abbrev Inputs (S : Suite) := Option S.InputPairs × Option (Bits S.n)
def inputs (x : Clock S) : Inputs S := (x.ideal.pairs,x.ideal.choice)
def fits (j : Inputs S) (x : Clock S) :=
  ((inputs x).1 = none ∨ (inputs x).1 = j.1) ∧
  ((inputs x).2 = none ∨ (inputs x).2 = j.2)

variable (F G : Script S) (j : Inputs S)
theorem fits_back (i x) (h : fits j (act F i x).2) : fits j x := by
  rcases i with ⟨l,u⟩|⟨_,_⟩|q
  · simp only [fits,inputs,act,input_ideal] at h
    unfold fits inputs
    cases u with
    | query => exact h
    | send =>
      simp only [inputStep] at h
      split at h
      · rename_i he
        exact ⟨.inl (Option.isNone_iff_eq_none.mp he.2),h.2⟩
      · exact h
    | choose =>
      simp only [inputStep] at h
      split at h
      · rename_i he
        exact ⟨h.1,.inl (Option.isNone_iff_eq_none.mp he.2)⟩
      · exact h
  · exact h
  · cases q with
    | deliver l => fin_cases l <;> rcases x with ⟨_,_⟩|⟨_,_⟩|⟨_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> exact h
    | _ => exact h

def matchesAt (j : Inputs S) :=
  F.key = G.key ∧ F.response = G.response ∧
  F.third (j.2.getD 0) = G.third (j.2.getD 0) ∧
  F.last (j.2.getD 0) (j.1.getD 0) = G.last (j.2.getD 0) (j.1.getD 0)

theorem matches_reply (he : matchesAt F G j) (i x) (h : fits j (act F i x).2) :
    (act F i x).1 = (act G i x).1 := by
  have hx := fits_back F j i x h
  obtain ⟨a,b,c,d⟩ := he
  have third (v : Bits S.n) (hv : (inputs x).2 = some v) : F.third v = G.third v := by
    have eq := hx.2.resolve_left (by simp [hv])
    simpa only [← eq,hv,Option.getD_some] using c
  have last (v : Bits S.n) (m : S.InputPairs) (hv : (inputs x).2 = some v)
      (hm : (inputs x).1 = some m) : F.last v m = G.last v m := by
    have eq := hx.2.resolve_left (by simp [hv])
    have eq' := hx.1.resolve_left (by simp [hm])
    simpa only [← eq,← eq',hv,hm,Option.getD_some] using d
  clear h hx
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  suffices notice F q x = notice G q x by exact congrArg Sum.inr this
  cases q with
  | inject => rfl
  | read l | deliver l =>
    fin_cases l <;> rcases x with ⟨_,_⟩|⟨_,_⟩|⟨_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
      simp [notice,emit,fromS,fromR,a,b] <;>
      first | exact third _ rfl | exact last _ _ rfl rfl

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
def showBook (T : S.Book) (F : Script S) :=
  closed (E.compile sid (fun _ => T) (act F) Y (.start none none) (Checkpoint.ambient sid B)) ρ

def value (T : S.Book) (F : Script S) := (showBook sid E Y ρ B T F true).toReal

theorem exchange {N : Type} [Fintype N] (T : S.Book) (f g : N → Script S)
    (perm : Inputs S → Equiv.Perm N)
    (law : ∀ j n, matchesAt (f n) (g (perm j n)) j) :
    (𝔼 n, value sid E Y ρ B T (f n)) = 𝔼 n, value sid E Y ρ B T (g n) := by
  simp only [value,showBook,partition E sid _ _ _ _ _ _ inputs,expect_sum_comm]
  refine sum_congr rfl fun j _ => Fintype.expect_equiv (perm j) _ _ fun n => ?_
  apply congrArg (fun p : PMF Bool => (p true).toReal)
  apply piece_congr _ _ _ _ _ _ _ _ (fits j)
  · intro x h; subst j; exact ⟨.inr rfl,.inr rfl⟩
  · exact fits_back _ _
  · exact fun _ _ => rfl
  · rintro (⟨_,_⟩|⟨_,_⟩|_) _ <;> rfl
  · exact matches_reply _ _ _ (law j n)

theorem cost {N : Type} [Fintype N] [Nonempty N] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (T : S.Book) (V : N → S.Book)
    (marks : N → Set S.Address) (dis : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n a, a ∉ marks n → V n a = T a) (F : Script S) :
    |(𝔼 n, value sid E Y ρ B (V n) F) - value sid E Y ρ B T F| ≤
      Q * 2 / √(Fintype.card N) := by
  let c : Unseen (fun _ => True) (fun _ : N => act F) (fun n _ => V n) (fun _ _ => T) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ h => (h trivial).elim,fun i x _ => .inl ⟨_,fun _ => rfl⟩,
     fun _ => T,fun _ _ _ => rfl,fun _ => marks,fun _ _ => dis,fun _ _ => off⟩
  have z := c.loss E sid Y (Checkpoint.ambient sid B) Ref hq ρ (.start none none)
  rw [expect_const univ_nonempty] at z
  exact z

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
