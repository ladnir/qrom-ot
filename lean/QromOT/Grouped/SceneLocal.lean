import QromOT.Grouped.Scene
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery
import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle

/-! # Counting evaluations of one slice in a compiled transcript -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open Cslib.Quantum.PurifiedOracle Cslib.Quantum.TableRegister
open Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open PadSwap (Word)

variable {Sid W X α β J : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref] [Fintype J] [DecidableEq J]
    {V : J → Type}

def count (W : Type) : ℕ ⊕ (QOp W ⊕ (Σ i : _, E.XL i ↪ W)) → ℕ
  | .inr (.inr ⟨.inr (_,.eval),_⟩) => 1
  | _ => 0

def routeCell (pick : S.Address → Option J) (u : Word E.address.width) : Option J :=
  match E.address.dec u with
  | some (t,x) => if t = sid then pick x else none
  | none => none

variable (pick : S.Address → Option J) (F : Cslib.Quantum.TableRegister.Table V → X → S.Table)
    (agree : ∀ x a H H', (∀ j, pick a = some j → H j = H' j) → F H x a = F H' x a)

include agree in
theorem local_eval (x : X) (g : State Sid S.Value) :
    IsLocalKraus (fun (_ : Unit) H =>
      (xorGate (E.answerAt sid (F H x) (g.answer E.answer E.address.dec)) :
        Matrix (Word E.Width) (Word E.Width) ℂ))
      (addrProj (b := E.width) (E.routeCell sid pick)) := by
  refine isLocalKraus_xorGate _ _ ?_
  intro u H H' h
  unfold routeCell at h
  unfold answerAt
  cases hu : E.address.dec u with
  | none => rfl
  | some a =>
    obtain ⟨t,a⟩ := a
    by_cases he : t = sid
    · subst t
      simp only [hu,↓reduceIte] at h
      simp only [↓reduceIte,agree x a H H' h]
    · simp [he]

include agree in
theorem local_compile (route : E.Route W X α β) (finish : α → β)
    (Y : E.CallerProgram W α) (x : X) (g : State Sid S.Value) {Q : ℕ}
    (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := V) Ref Q (fun H => E.compileWith sid (F H) route finish Y x g) := by
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .pure (finish a)
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W α) _ at h
    obtain ⟨hle,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change TableLocal _ _ (fun H => E.compileWith sid (F H) route finish (.liftBind q next) x g)
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ (fun a => ih a _ _ (hcont a))
    · exact .same e u _ (ih () _ _ (hcont ()))
    · exact .measure e _ (fun a => ih a _ _ (hcont a))
    · cases hr : route i next x g with
      | inl y => exact ih y.1 y.2 g (hcont y.1)
      | inr z => exact .pure z
    · change 1 ≤ Q at hle
      refine .mono (Nat.sub_add_cancel hle).le ?_
      refine .query e (fun H => xorGate (E.answerAt sid (F H x)
        (g.answer E.answer E.address.dec))) _
        (isLocalKraus_placedGate Ref e (local_eval E sid pick F agree x g)) _ (ih () x g (hcont ()))
    · exact ih _ x _ (hcont _)

end QromOT.BatchOT.Grouped.Shape.Encoding
