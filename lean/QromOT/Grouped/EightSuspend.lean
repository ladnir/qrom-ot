import QromOT.Grouped.EightRunCheckReal

/-! # Stopping immediately before the unique packet check

The suspended continuation includes all later calls, including coherent
queries, foreign writes and the adaptive last payload.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
variable {Sid W : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
  (T : S.Book) (k : S.KeysMsg) (f : Rule S)

abbrev Closed (W : Type) := ProbOracleComp (ClosedPorts W)
abbrev Halt (S : Suite) (W : Type) := Bool ⊕ (Request S × (Result S → Closed W Bool))

def suspend : E.Route W (Before S) Bool (Halt S W) :=
  fun i next m g =>
    match pre k i m with
    | .inl y => .inl y
    | .inr (a,r) => .inr (.inr (a,fun x =>
        E.compile sid (fun _ => T) (post k x) (next (r x)) (enter a) g))

def cut (Y : E.CallerProgram W Bool) :=
  E.compileWith sid (fun _ => T) (suspend E sid T k) Sum.inl Y

def continueWith : Halt S W → Closed W Bool
  | .inl a => pure a
  | .inr (a,r) => r (f a)

theorem frozen (Y : E.CallerProgram W Bool) (m : After S) (g : GlobalState S Sid) :
    E.compile sid (fun _ => T) (step k f) Y (.inr m) g =
      E.compile sid (fun _ => T) (post k (f m.req)) Y m g := by
  unfold compile
  induction Y using OracleComp.induction generalizing m g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg _ (funext fun a => ih a _ _)
    · exact congrArg _ (funext fun a => ih a _ _)
    · let y := post k (f m.req) i m
      have h := ih y.1 y.2 g
      dsimp only [y] at h
      rw [stable] at h
      exact h
    · exact congrArg _ (funext fun _ => ih () _ _)
    · exact ih _ _ _

theorem splice (Y : E.CallerProgram W Bool) (m : Before S) (g : GlobalState S Sid) :
    E.compile sid (fun _ => T) (step k f) Y (.inl m) g =
      (cut E sid T k Y m g >>= continueWith f) := by
  unfold compile cut
  induction Y using OracleComp.induction generalizing m g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      (E.compileWith _ _ _ _ (.liftBind q next) _ _ >>= _)
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _)
    · dsimp only [step,suspend]
      cases pre k i m with
      | inl y => exact ih y.1 y.2 g
      | inr a =>
        obtain ⟨a,r⟩ := a
        exact frozen E sid T k f (next (r (f a))) (enter a) g
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () _ _)
    · exact ih _ _ _

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
