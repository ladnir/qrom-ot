import QromOT.Grouped.PublicLaw
import QromOT.Grouped.CorruptReceiver
/-! # Adaptive inputs in public transcripts

Only the first accepted inputs affect the transcript. We partition at
termination and reindex the remaining coins separately on each summand.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

abbrev Inputs (P : Params) := Option P.Pairs × Option P.Choice
def inputs (x : Clock P) : Inputs P := (x.ideal.senderMsgs,x.ideal.receiverChoice)
def fits (j : Inputs P) (x : Clock P) :=
  ((inputs x).1 = none ∨ (inputs x).1 = j.1) ∧
  ((inputs x).2 = none ∨ (inputs x).2 = j.2)

variable (F G : Book S) (j : Inputs P)
theorem fits_back (i x) (h : fits j (act F i x).2) : fits j x := by
  rcases i with ⟨l,u⟩|⟨_,_⟩|q
  · rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases l <;> cases u <;> first
      | exact h
      | exact ⟨.inl rfl,h.2⟩
      | exact ⟨h.1,.inl rfl⟩
  · exact h
  · cases q with
    | deliver l => fin_cases l <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> exact h
    | _ => exact h

def matchesAt (j : Inputs P) :=
  F.key = G.key ∧ F.response = G.response ∧
  F.third (j.2.getD 0) = G.third (j.2.getD 0) ∧
  F.last (j.2.getD 0) (j.1.getD 0) = G.last (j.2.getD 0) (j.1.getD 0)

theorem matches_reply (he : matchesAt F G j) (i x) (h : fits j (act F i x).2) :
    (act F i x).1 = (act G i x).1 := by
  obtain ⟨a,b,c,d⟩ := he
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  cases q with
  | inject => rfl
  | read l | deliver l =>
    fin_cases l <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
      first | rfl | (simp [fits,inputs,act,advance,Clock.ideal] at h
                     first | simp only [← h.2,Option.getD_some] at c d
                           | simp only [← h,Option.getD_some] at c d
                     try simp only [← h.1,Option.getD_some] at d
                     simp [act,notice,emit,fromS,fromR,a,b,c,d])
                  | simp [act,notice,emit,fromS,fromR,a,b]

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
def value (T : S.Table) (F : Book S) := (showBook T sid E Y ρ B F true).toReal

theorem exchange {N : Type} [Fintype N] (T : S.Table) (f g : N → Book S)
    (perm : Inputs P → Equiv.Perm N)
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
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (T : S.Table) (V : N → S.Table)
    (marks : N → Set S.Address) (dis : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n a, a ∉ marks n → V n a = T a) (F : Book S) :
    |(𝔼 n, value sid E Y ρ B (V n) F) - value sid E Y ρ B T F| ≤
      Q * 2 / √(Fintype.card N) := by
  let c : Unseen (fun _ => True) (fun _ : N => act F) (fun n _ => V n) (fun _ _ => T) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ h => (h trivial).elim,fun i x _ => .inl ⟨_,fun _ => rfl⟩,
     fun _ => T,fun _ _ _ => rfl,fun _ => marks,fun _ _ => dis,fun _ _ => off⟩
  have z := c.loss E sid Y (Checkpoint.ambient sid B) Ref hq ρ (.start none none)
  rw [expect_const univ_nonempty] at z
  exact z

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
