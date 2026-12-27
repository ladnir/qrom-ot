import QromOT.Grouped.EightSlotSwap

/-! # Query losses before and after each disclosure -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)
variable (T : S.Book) (U : Tags S) (V : Outputs S) (t : Split.Local S) (d : Odd S)

def tagSet (S : Suite) (n : Salt) : Set S.Address :=
  {a | ∃ i : S.Input .tag, i.1 = n ∧ a = ⟨.tag,i⟩}
def outSet (S : Suite) (n : Salt) : Set S.Address :=
  {a | ∃ i : S.Input .output, i.1 = n ∧ a = ⟨.output,i⟩}

variable {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
include hq in
theorem delay_tag (r : Bool) :
    |(𝔼 n, run sid E Y ρ g T U V (eta t n) d r r true false) -
     (𝔼 n, run sid E Y ρ g T U V (eta t n) d r r false false)| ≤
      Q * 2 / √(Fintype.card Salt) := by
  apply clock_loss sid E Y ρ g hq
    (fun n => branch T U V (eta t n) d r r)
    (fun n => banks T U V (eta t n) d r r true false)
    (fun n => banks T U V (eta t n) d r r false false)
    (fun _ => overlay T U V) (fun x => keyOf x = none) (fun _ => tagSet S)
  · exact fun _ _ hp hy => hp.keys.elim id (fun e => e.trans hy)
  · rintro n ⟨_|_|_,_⟩ hx <;> first | rfl | exact (hx rfl).elim
  · rintro ⟨_|_|_,_⟩ hx n m <;> first | rfl | cases hx
  · rintro ⟨_|_|_,_⟩ hx n <;> first | rfl | cases hx
  · intro _ _ a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl,rfl⟩ ⟨j,rfl,h⟩
    exact hab (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2))
  · rintro ⟨a,b⟩ hx n ⟨p,i⟩ hi
    cases a with
    | initial =>
      change overlay T (hideTag U n) V ⟨p,i⟩ = _
      cases p with
      | tag => exact ite_eq_right (show i.1 ≠ n from fun e => hi ⟨i,e,rfl⟩)
      | _ => rfl
    | _ => cases hx

include hq in
theorem delay_output (r : Bool) :
    |(𝔼 n, run sid E Y ρ g T U V (zeta t n) d r r true true) -
     (𝔼 n, run sid E Y ρ g T U V (zeta t n) d r r true false)| ≤
      Q * 2 / √(Fintype.card Salt) := by
  apply clock_loss sid E Y ρ g hq
    (fun n => branch T U V (zeta t n) d r r)
    (fun n => banks T U V (zeta t n) d r r true true)
    (fun n => banks T U V (zeta t n) d r r true false)
    (banks T U V t d r r true false) (fun x => lastOf x = none) (fun _ => outSet S)
  · exact fun _ _ hp hy => hp.last.elim id (fun e => e.trans hy)
  · rintro n ⟨_|_|_,_⟩ hx <;> first | rfl | exact (hx rfl).elim
  · rintro ⟨_|_|_,_⟩ hx n m <;> cases r <;> first | rfl | cases hx
  · rintro ⟨_|_|_,_⟩ hx n <;> first | rfl | cases hx
  · intro _ _ a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl,rfl⟩ ⟨j,rfl,h⟩
    exact hab (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2))
  · rintro ⟨a,b⟩ hx n ⟨p,i⟩ hi
    cases a with
    | finished => cases hx
    | _ =>
      cases p with
      | output => exact ite_eq_right (show i.1 ≠ n from fun e => hi ⟨i,e,rfl⟩)
      | _ => rfl

def marks (x : Log S) (e : Odd S) : Set S.Address :=
  {a | banks T U V t e true true false false x a ≠ overlay (visible T t x) U V a}

theorem disjoint (x : Log S) : Pairwise (Function.onFun Disjoint (marks T U V t x)) := by
  intro d e h
  apply Set.disjoint_left.mpr
  rintro ⟨p,a⟩ h₁ h₂
  rcases x with ⟨s,b⟩
  cases s with
  | initial => exact h₁ rfl
  | replied k _ =>
    cases p with
    | tag =>
      obtain ⟨i,rfl⟩ := tagChange T U t k d a h₁
      obtain ⟨j,he⟩ := tagChange T U t k e _ h₂
      exact h (tagDisjoint T t k d he.symm)
    | _ => exact h₁ rfl
  | finished k M u =>
    cases p with
    | tag =>
      obtain ⟨i,rfl⟩ := tagChange T U t k d a h₁
      obtain ⟨j,he⟩ := tagChange T U t k e _ h₂
      exact h (tagDisjoint T t k d he.symm)
    | output =>
      obtain ⟨i,rfl⟩ := outChange T V t k d M u a h₁
      obtain ⟨j,he⟩ := outChange T V t k e M u _ h₂
      exact h (outDisjoint T t k d u he.symm)
    | _ => exact h₁ rfl

include hq in
theorem erase :
    |(𝔼 e, run sid E Y ρ g T U V t e true true false false) -
      score sid E Y ρ g (visible (overlay T U V) t) (strategy (overlay T U V) t)| ≤
        Q * 2 / √(Fintype.card (Odd S)) := by
  apply all_loss sid E Y ρ g hq (fun e => banks T U V t e true true false false)
    (marks T U V t) (strategy (overlay T U V) t) _ (disjoint T U V t)
  intro x e a ha
  rw [← overlay_visible]
  exact not_not.mp ha

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
