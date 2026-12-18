import QromOT.Grouped.SceneLaw
import QromOT.Grouped.PadComparison

/-! # Splitting a run on its final classical record -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

variable {Sid W Ref X α β γ Ω : Type} [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (v : X → S.Table) (a : Action S X)

def terminal (finish : α → X → β) :
    E.CallerProgram W α → X → GlobalState S Sid → ProbOracleComp (ClosedPorts W) β
  | .pure y,x,_ => pure (finish y x)
  | .liftBind (.inl n) next,x,g =>
    .liftBind (.inl n) fun r => terminal finish (next r) x g
  | .liftBind (.inr (.inl op)) next,x,g =>
    .liftBind (.inr (.inl op)) fun r => terminal finish (next r) x g
  | .liftBind (.inr (.inr ⟨.inl i,_⟩)) next,x,g =>
    terminal finish (next (a i x).1) (a i x).2 g
  | .liftBind (.inr (.inr ⟨.inr (_, .eval),e⟩)) next,x,g =>
    .liftBind (.inr (.inl (E.gate sid W e (v x) g))) fun _ =>
      terminal finish (next ()) x g
  | .liftBind (.inr (.inr ⟨.inr (c, .program ws),_⟩)) next,x,g =>
    terminal finish (next (g.program c ws).1) x (g.program c ws).2

theorem terminal_map (finish : α → X → β) (f : β → γ) (Y : E.CallerProgram W α)
    (x : X) (g : GlobalState S Sid) :
    (f <$> E.terminal sid v a finish Y x g) =
      E.terminal sid v a (fun y s => f (finish y s)) Y x g := by
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change (f <$> E.terminal _ _ _ _ (.liftBind q next) x g) =
      E.terminal _ _ _ _ (.liftBind q next) x g
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,terminal]
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun y => ih y _ _)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun y => ih y _ _)
    · exact ih _ _ _
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () _ _)
    · exact ih _ _ _

theorem forget (Y : E.CallerProgram W α) (x : X) (g : GlobalState S Sid) :
    E.terminal sid v a (fun y _ => y) Y x g = E.compile sid v a Y x g := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.terminal _ _ _ _ (.liftBind q next) x g =
      E.compileWith _ _ _ _ (.liftBind q next) x g
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,compileWith]
    · exact congrArg _ (funext fun y => ih y _ _)
    · exact congrArg _ (funext fun y => ih y _ _)
    · exact ih _ _ _
    · exact congrArg _ (funext fun _ => ih () _ _)
    · exact ih _ _ _

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) (ρ : Device W Ref)

theorem terminal_law (f : Bool × X → β) :
    (closed (E.terminal sid v a Prod.mk Y x g) ρ).map f =
    closed (E.terminal sid v a (fun y s => f (y,s)) Y x g) ρ := by
  rw [← terminal_map E sid v a Prod.mk f]
  simp only [closed,ProbOracleComp.runWith_map,PMF.map_comp]
  rfl

variable [DecidableEq Ω] (key : X → Ω)

def piece (j : Ω) := closed
  (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ

theorem partition [Fintype Ω] :
    (closed (E.compile sid v a Y x g) ρ true).toReal =
      ∑ j, (E.piece sid v a Y x g ρ key j true).toReal := by
  let p := closed (E.terminal sid v a Prod.mk Y x g) ρ
  have law (f : Bool × X → Bool) := terminal_law E sid v a Y x g ρ f
  rw [← forget,← law Prod.fst]
  refine (PadSwap.split_pmf p (fun s => key s.2) (fun s => PMF.pure s.1)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold piece
  rw [← law (fun s => if key s.2 = j then s.1 else false)]
  simp only [PMF.map,Function.comp_def,apply_ite PMF.pure]
  rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
