import QromOT.Grouped.EightDelivery
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held State controller_private)
open Honest QromOT.BatchOT.Global.AuthenticatedAbsorb

variable {S : Suite} {Sid AQ AR W α : Type} {LA : ℕ → AQ → Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))


variable [DecidableEq Sid]
abbrev Word (n : ℕ) := Fin n → Bool

def answerAt (T : S.Book) (rest : Word E.address.width → Word E.width)
    (u : Word E.address.width) : Word E.width :=
  match E.address.dec u with
  | some (i,x) => if i = sid then E.answer x (T x) else rest u
  | none => rest u

/-- Two global resources agree away from the reserved instance. -/
def ForeignEq (g g' : State Sid S.Value) :=
  ∀ t, t ≠ sid → localTable t g = localTable t g'

omit [DecidableEq Sid] in
theorem ForeignEq.refl (g : State Sid S.Value) : ForeignEq sid g g := fun _ _ => rfl

variable {sid} {g g' : State Sid S.Value}

theorem ForeignEq.write (h : ForeignEq sid g g') (c : GlobalPort.Caller (Position Sid 2))
    (w : Writes S.Value) :
    (g.program c w).1 = (g'.program c w).1 ∧
      ForeignEq sid (g.program c w).2 (g'.program c w).2 := by
  rcases c with _|_|⟨i,_|p⟩
  · exact ⟨rfl,h⟩
  · exact ⟨rfl,h⟩
  · refine ⟨rfl, fun t ht => funext fun x => ?_⟩
    have e := congrFun (h t ht) x
    unfold localTable at *
    rw [State.lookup_program,State.lookup_program,e]
  · exact ⟨rfl,h⟩

theorem ForeignEq.private_write (h : ForeignEq sid g g') (w : Writes S.Value) :
    ForeignEq sid (g.program (.component (⟨sid,none⟩ : Position Sid 2)) w).2 g' :=
  fun t ht => Eq.trans (by funext x; simp [localTable,State.lookup_program,ht]) (h t ht)

theorem ForeignEq.response (h : ForeignEq sid g g') :
    E.answerAt sid (localTable sid g) (g'.answer E.answer E.address.dec) =
      g.answer E.answer E.address.dec := by
  funext u
  unfold answerAt
  cases hx : E.address.dec u with
  | none => simp [State.answer, CompressedOracle.typedTableAnswer, hx]
  | some a =>
    obtain ⟨t,x⟩ := a
    rw [State.answer_some _ _ hx,State.answer_some _ _ hx]
    dsimp only
    by_cases ht : t = sid
    · subst t; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right ht]
      exact congrArg _ (congrFun (h t ht).symm x)

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {S : Suite}

variable {Sid W Ref X α β : Type} (E : S.Encoding Sid) [DecidableEq Sid] (sid : Sid)

abbrev GlobalState (S : Suite) (Sid : Type) := State Sid S.Value

def gate (W : Type) (e : Fin E.Width ↪ W) (T : S.Book) (g : GlobalState S Sid) : QOp W :=
  ⟨E.Width,e,.unitary (xorGate (E.answerAt sid T (g.answer E.answer E.address.dec)))⟩

abbrev Route (W X α β : Type) :=
  (i : _) → (CR S i → E.CallerProgram W α) → X → GlobalState S Sid → (CR S i × X) ⊕ β

def compileWith (view : X → S.Book) (route : E.Route W X α β) (finish : α → β) :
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

abbrev Action (S : Suite) (X : Type) := (i : _) → X → CR S i × X

def compile (view : X → S.Book) (act : Action S X) (Y : E.CallerProgram W α) :=
  E.compileWith sid view (fun i _ x _ => .inl (act i x)) id Y

def closed [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : ProbOracleComp (ClosedPorts W) α)
    (ρ : Device W Ref) := (ProbOracleComp.runWith (closedHandler W) Y ρ).map Prod.fst

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {S : Suite}

variable {ι M X Sid W Ref α : Type} {I : ι → Type}

open Honest

structure Implements [DecidableEq Sid] (sid : Sid) (C : Finset (Fin 2))
    (D : Model S Sid M) (view : X → S.Book) (act : Action S X)
    (rel : X → M → Prop) : Prop where
  table : ∀ x m, rel x m → localTable sid (D.oracle m) = view x
  move : ∀ i x m, rel x m → ∃ m', D.classical i m = PMF.pure ((act i x).1,m') ∧
    rel (act i x).2 m' ∧ ForeignEq sid (D.oracle m') (D.oracle m)
  write : ∀ c w x m, rel x m → c ∈ GlobalPort.outside (ProgrammableRO.held sid 2)
      ProgrammableRO.Position.party C →
    let g := ((D.oracle m).program c w).2
    rel x (D.update m g) ∧ D.oracle (D.update m g) = g

variable [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    {sid : Sid} {C : Finset (Fin 2)} {D : Model S Sid M} {view : X → S.Book} {act : Action S X}
    {rel : X → M → Prop} (E : S.Encoding Sid)

theorem Implements.law (proof : Implements sid C D view act rel) (Y : E.CallerProgram W α)
    (ok : E.allowed sid C Y) (x : X) (m : M) (h : rel x m) (g : GlobalState S Sid)
    (hg : ForeignEq sid (D.oracle m) g) (ρ : Device W Ref) :
    Honest.observe (E.kernel D W Ref) Y (m,ρ) =
      Honest.observe (closedHandler W) (E.compile sid view act Y x g) ρ := by
  induction Y using OracleComp.induction generalizing x m g ρ with
  | pure a =>
    change _ = Honest.observe (closedHandler W) (pure a) ρ
    simp [Honest.observe]
  | query_bind q next ih =>
    change Honest.observe _ (.liftBind q next) _ = Honest.observe _ (E.compile sid view act (.liftBind q next) x g) ρ
    have ho := OracleComp.QueriesSatisfy.liftBind_iff.mp ok
    rcases q with n | op | ⟨i | ⟨c,_|ws⟩,e⟩
    · rw [obs_draw,compile,compileWith,obs_draw]
      exact congrArg _ (funext fun a => ih a (ho.2 a) x m h g hg ρ)
    · rw [obs_step,compile,compileWith,obs_step,kernel,PMF.bind_map]
      exact congrArg _ (funext fun a => ih a.1 (ho.2 a.1) x m h g hg a.2)
    · obtain ⟨m',hm,hr,hf⟩ := proof.move i x m h
      simp only [obs_step,compile,compileWith,kernel,hm,PMF.pure_map,PMF.pure_bind]
      exact ih _ (ho.2 _) _ m' hr g (fun t ht => (hf t ht).trans (hg t ht)) ρ
    · have a := ForeignEq.response E hg
      rw [proof.table _ _ h] at a
      simp only [obs_step,compile,compileWith,kernel,PMF.bind_map]
      rw [← a]
      refine congrArg _ (funext fun y => ?_)
      exact ih () (ho.2 ()) x m h g hg y.2
    · obtain ⟨ha,hb⟩ := hg.write c ws
      obtain ⟨hr,hg'⟩ := proof.write c ws x m h ho.1
      rw [obs_step,compile,compileWith,kernel,PMF.pure_bind]
      dsimp only
      rw [ha]
      exact ih _ (ho.2 _) x _ hr _ (by rw [hg']; exact hb) ρ

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
