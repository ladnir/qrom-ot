import QromOT.Grouped.Authority
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-! # Classical transcripts with a coherent, session-scoped public oracle

The transcript determines the local answers. The caller keeps the rest
of the global state and may program other sessions at any point.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

variable {Sid W Ref X α β : Type} (E : S.Encoding Sid) [DecidableEq Sid] (sid : Sid)

abbrev GlobalState (S : Shape P) (Sid : Type) := State Sid S.Value

def gate (W : Type) (e : Fin E.Width ↪ W) (T : S.Table) (g : GlobalState S Sid) : QOp W :=
  ⟨E.Width,e,.unitary (xorGate (E.answerAt sid T (g.answer E.answer E.address.dec)))⟩

abbrev Route (W X α β : Type) :=
  (i : _) → (CR S i → E.CallerProgram W α) → X → GlobalState S Sid → (CR S i × X) ⊕ β

def compileWith (view : X → S.Table) (route : E.Route W X α β) (finish : α → β) :
    E.CallerProgram W α → X → GlobalState S Sid → ProbOracleComp (ClosedPorts W) β
  | .pure a,_,_ => pure (finish a)
  | .liftBind (.inl n) next,x,g =>
    .liftBind (.inl n) fun r => compileWith view route finish (next r) x g
  | .liftBind (.inr (.inl op)) next,x,g =>
    .liftBind (.inr (.inl op)) fun r => compileWith view route finish (next r) x g
  | .liftBind (.inr (.inr ⟨.inl i,_⟩)) next,x,g =>
    match route i next x g with
    | .inl (a,t) => compileWith view route finish (next a) t g
    | .inr y => pure y
  | .liftBind (.inr (.inr ⟨.inr (_, .eval),e⟩)) next,x,g =>
    .liftBind (.inr (.inl (E.gate sid W e (view x) g))) fun _ =>
      compileWith view route finish (next ()) x g
  | .liftBind (.inr (.inr ⟨.inr (c, .program ws),_⟩)) next,x,g =>
    compileWith view route finish (next (g.program c ws).1) x (g.program c ws).2

abbrev Action (S : Shape P) (X : Type) := (i : _) → X → CR S i × X

def compile (view : X → S.Table) (act : Action S X) (Y : E.CallerProgram W α) :=
  E.compileWith sid view (fun i _ x _ => .inl (act i x)) id Y

def closed [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : ProbOracleComp (ClosedPorts W) α)
    (ρ : Device W Ref) := (ProbOracleComp.runWith (closedHandler W) Y ρ).map Prod.fst

end QromOT.BatchOT.Grouped.Shape.Encoding
