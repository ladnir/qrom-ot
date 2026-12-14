module

public import CslibFrontier.Languages.Probabilistic.Oracle

/-!
# Maps and binds of oracle programs

Rewriting lemmas for `ProbOracleComp`, each proved by induction on the program, that several
files of the port had each proved as private copies. Each is stated once here, in the namespace
`EchoOT.BatchOTq`. (The former `Generic/CompBad.lean` had private copies of the first two; its
lemmas moved to cslib's `Quantum/CompUntilBad.lean`, which uses the core `Functor` and `bind` laws
instead.)

## Main results

* `map_map_eq_bind`, `map_bind_eq_bind`, `map_map_map`.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open Cslib

/-- Two maps are one bind (by induction on the program). -/
theorem map_map_eq_bind {Q : Type} {spec : Q → Type} {α β γ : Type} (f : α → β)
    (g : β → γ) (x : ProbOracleComp spec α) : g <$> (f <$> x) = x >>= fun a => pure (g (f a)) := by
  induction x with
  | pure a => rfl
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

/-- A map followed by a bind is one bind (by induction on the program). -/
theorem map_bind_eq_bind {Q : Type} {spec : Q → Type} {α β γ : Type} (f : α → β)
    (k : β → ProbOracleComp spec γ) (x : ProbOracleComp spec α) :
    (f <$> x) >>= k = x >>= fun a => k (f a) := by
  induction x with
  | pure a => rfl
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

/-- Three maps are one (by induction on the program). -/
theorem map_map_map {Q : Type} {spec : Q → Type} {α β γ δ : Type} (f : α → β) (g : β → γ)
    (h : γ → δ) (x : ProbOracleComp spec α) :
    h <$> (g <$> (f <$> x)) = (fun a => h (g (f a))) <$> x := by
  induction x with
  | pure a => rfl
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

end EchoOT.BatchOTq
