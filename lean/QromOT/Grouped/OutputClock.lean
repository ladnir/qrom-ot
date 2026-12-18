import QromOT.Grouped.Slots
/-! # The fresh output salt stays private until the last response -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (δ : Odd P)

def outSet (S : Shape P) (n : P.OutSalt) : Set S.Address :=
  { a | ∃ j v z, a = ⟨.output,n,j,v,z⟩ }

theorem out_disjoint (S : Shape P) : Pairwise (Function.onFun Disjoint (outSet S)) := by
  intro n m e
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,b,z,rfl⟩ ⟨j,v,y,h⟩
  exact e (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2))

def zeroOut (n : P.OutSalt) : S.Table
  | ⟨.output,m,x⟩ => if m = n then 0 else T ⟨.output,m,x⟩
  | a => T a

theorem zero_off (n : P.OutSalt) (a : S.Address) (ha : a ∉ outSet S n) :
    zeroOut T n a = T a := by
  rcases a with ⟨p,x⟩
  cases p <;> try rfl
  rcases x with ⟨m,j,v,z⟩
  exact ite_eq_right (fun he => ha ⟨j,v,z,by rw [he]⟩)

def outputTable (b : Bool) (p : Option (Hidden.Masks P)) (x : Log S) : S.Table :=
  match lastOf x,p with
  | some (M,u), some noise => (Hidden.outputs s δ u).write T (Hidden.padValue s u M noise)
  | some _, none => T
  | none, _ => if b then zeroOut T s.finalSalt else T

def outputView (b : Bool) (p : Option (Hidden.Masks P)) (x : Log S) :=
  ordinary (outputTable T s δ b p x) s h x

def outputStrategy (p : Option (Hidden.Masks P)) : Strategy S where
  first := (literal T s h δ).first
  last k M u := match p with
    | none => (literal T s h δ).last k M u
    | some noise => Hidden.hiddenPayload T s u noise (select M (recover s u))

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

def outputScore (b : Bool) (p : Option (Hidden.Masks P)) :=
  score sid E Y ρ g (outputView T s h δ b p) (outputStrategy T s h δ p)

theorem output_cost [Nonempty P.OutSalt] {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (p : Option (Hidden.Masks P)) :
    |(𝔼 n, outputScore T {s with finalSalt := n} h δ sid E Y ρ g true p) -
     (𝔼 n, outputScore T {s with finalSalt := n} h δ sid E Y ρ g false p)| ≤
      Q * 2 / √(Fintype.card P.OutSalt) := by
  apply clock_loss sid E Y ρ g hq
    (fun n => outputStrategy T {s with finalSalt := n} h δ p)
    (fun n => outputView T {s with finalSalt := n} h δ true p)
    (fun n => outputView T {s with finalSalt := n} h δ false p)
    (ordinary T s h) (fun x => lastOf x = none) (fun _ => outSet S)
  · exact fun _ _ hp hy => hp.last.elim id (fun e => e.trans hy)
  · intro n x hx
    unfold outputView outputTable
    cases he : lastOf x with
    | none => exact (hx he).elim
    | some a => cases p <;> rfl
  · rintro ⟨_|_|_,_⟩ hx n m <;> first | rfl | cases hx
  · intro x hx n
    unfold outputView outputTable
    rw [hx]
    rfl
  · exact fun _ _ => out_disjoint S
  · intro x hx n a ha
    unfold outputView outputTable
    rw [hx]
    have e : CoreSame T (zeroOut T n) := by
      intro d _ hd x
      cases d <;> first | rfl | contradiction
    exact ordinary_off T s h _ e x a (zero_off T n a ha)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
