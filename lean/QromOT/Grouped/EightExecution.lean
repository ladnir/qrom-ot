import QromOT.Grouped.EightMount
import QromOT.Grouped.EightEndpoints
import QromOT.Global.Receiver.IndependentProgramming

/-! # Endpoint semantics without the zero scratch register

This is a normal form for analyzing the two live machines. The public
evaluation still acts coherently on the caller's donated wires. The
programming operation still uses the stamped identity and the same global
resource state, including writes outside the reserved namespace.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOT.Global.AuthenticatedAbsorb QromOT.BatchOT.Global
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

variable {S : Suite} {Sid W Ref α : Type} (E : S.Encoding Sid)

abbrev CL (S : Suite) := Sum.elim (LP S) (Sim.Lend S 0)
abbrev CR (S : Suite) := execSpec 2 S.Request S.Result (Sim.Control S) (Sim.Return S)
abbrev XL := Sum.elim (CL S) (Stamped (Position Sid 2) (E.setupL 0))
abbrev XR (S : Suite) (Sid : Type) := CR S ⊕ₒ Stamped (Position Sid 2) (setupR S)
abbrev Endpoint := QMachine E.RealW (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid)
abbrev CallerProgram (W α : Type) := ProbOracleComp (QPorts W E.XL (XR S Sid)) α
abbrev Device (W Ref : Type) [Wires W] [Fintype Ref] := DeviceState (Wires.card W) Ref Unit

structure Model (S : Suite) (Sid X : Type) where
  classical : (i : _) → X → PMF (CR S i × X)
  oracle : X → State Sid S.Value
  update : X → State Sid S.Value → X

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [DecidableEq Sid] {X : Type}
  (D : Model S Sid X)

def kernel (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :
    (q : _) → StateT (X × Device W Ref) PMF (QPorts W E.XL (XR S Sid) q)
  | .inl op => fun (s,ρ) =>
      (closedHandler W (.inl op) ρ).map fun y => (y.1,s,y.2)
  | .inr ⟨.inl i,_⟩ => fun (s,ρ) =>
      (D.classical i s).map fun y => (y.1,y.2,ρ)
  | .inr ⟨.inr (_, .eval),e⟩ => fun (s,ρ) =>
      (closedHandler W (.inl ⟨E.Width,e,.unitary
        (xorGate ((D.oracle s).answer E.answer E.address.dec))⟩) ρ).map fun y => (y.1,s,y.2)
  | .inr ⟨.inr (c, .program ws),_⟩ => fun (s,ρ) =>
      let b := (D.oracle s).program c ws
      PMF.pure (b.1,D.update s b.2,ρ)

def play (μ : PMF X) (Y : E.CallerProgram W α) (ρ : Device W Ref) : PMF α :=
  μ.bind fun s => (ProbOracleComp.runWith (E.kernel D W Ref) Y (s,ρ)).map Prod.fst

variable (B : E.Endpoint) (F : Model S Sid B.State)

def pad (E : S.Encoding Sid) {X W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (x : X × Device W Ref) : X × Device (W ⊕ E.RealW) Ref :=
  (x.1,zeroExtend x.2 E.Width)

theorem play_eq (Y : E.CallerProgram W α) (ρ : Device W Ref)
    (h : ∀ q s, (E.kernel F W Ref q s).map (fun y => (y.1,E.pad y.2)) =
      B.closedCall W Ref q (E.pad s)) :
    B.run Y ρ = E.play F B.init.eval Y ρ := by
  rw [QMachine.run_eq_closedCall]
  apply congrArg (PMF.bind _)
  funext s
  have e := ProbOracleComp.runWith_map_state (E.kernel F W Ref)
    (B.closedCall W Ref) E.pad h Y (s,ρ)
  refine (congrArg (PMF.map Prod.fst) e.symm).trans ?_
  rw [PMF.map_comp]
  rfl


end QromOT.BatchOT.Grouped.Eight.Suite.Encoding

namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOT.Global
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {S : Suite} {Sid W Ref α : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (B : E.Endpoint) (F : Model S Sid B.State)

structure PublicLaw : Prop where
  eval : ∀ c s, ((B.handle (.inr (c,.eval))).run s) = (do
    WriteExecution.evalOn Function.Embedding.inr
      (xorGate ((F.oracle s).answer E.answer E.address.dec))
    return ((),s))
  program : ∀ c ws s, ((B.handle (.inr (c,.program ws))).run s) =
    let b := (F.oracle s).program c ws
    pure (b.1,F.update s b.2)

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem from_classical (hp : E.PublicLaw B F)
    (hc : ∀ (i : _) (e : CL S i ↪ W) s (ρ : Device W Ref),
      B.closedCall W Ref (.inr ⟨.inl i,e⟩) (s,zeroExtend ρ E.Width) =
        (F.classical i s).map (fun y => (y.1,y.2,zeroExtend ρ E.Width)))
    (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    B.run Y ρ = E.play F B.init.eval Y ρ := by
  apply play_eq
  rintro (op | ⟨i | ⟨c,_ | ws⟩,e⟩) ⟨s,d⟩
  · rw [QMachine.closedCall_inl]
    change ((closedHandler W (.inl op) d).map _).map _ =
      (closedHandler (W ⊕ E.RealW) (.inl (op.map Function.Embedding.inl))
        (zeroExtend d (Wires.card E.RealW))).map _
    rw [← ReceiverIndependentProgramming.closedHandler_scratch,PMF.map_comp,PMF.map_comp]
    rfl
  · exact (PMF.map_comp ..).trans (hc i e s d).symm
  · let op : QOp W := ⟨E.Width,e,.unitary (xorGate ((F.oracle s).answer E.answer E.address.dec))⟩
    erw [QMachine.closedCall_inr,hp.eval,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query]
    change ((closedHandler W (.inl op) d).map _).map _ =
      ((closedHandler (W ⊕ E.RealW) (.inl (op.map Function.Embedding.inl))
        (zeroExtend d (Wires.card E.RealW))).bind _).map _
    rw [← ReceiverIndependentProgramming.closedHandler_scratch,PMF.bind_map,PMF.map_bind,PMF.map_comp]
    unfold PMF.map
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    rcases v with ⟨⟨⟩,d'⟩
    dsimp only [Function.comp_apply]
    erw [ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_bind]
    rfl
  · erw [QMachine.closedCall_inr,hp.program,ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure,PMF.pure_map]
    rw [PMF.pure_map]
    rfl

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1500000

variable {S : Suite} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)

def plainReal (S : Suite) : Model S Sid (S.Memory × State Sid S.Value) where
  oracle := Prod.snd
  update s g := (s.1,g)
  classical
    | .inl (i,x) => fun (st,g) =>
      let y := party C i x st
      PMF.pure (y.1,y.2,g)
    | .inr (.inl _) => fun s => PMF.pure (.inl none,s)
    | .inr (.inr q) => fun (st,g) =>
      let y := (network C q st).step (localTable sid g)
      PMF.pure (.inr y.1,y.2,g)

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [DecidableEq Sid]

theorem splitC : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by revert C; decide

omit [DecidableEq Sid] in
theorem plain_reply (B : E.Endpoint)
    (i : _) (e : CL S i ↪ W) (s t : B.State) (r : CR S i) (ρ : Device W Ref)
    (h : ((B.handle (.inl i)).run s) = pure (r,t)) :
    B.closedCall W Ref (.inr ⟨.inl i,e⟩) (s,zeroExtend ρ E.Width) =
      (PMF.pure (r,t)).map fun y => (y.1,y.2,zeroExtend ρ E.Width) := by
  erw [QMachine.closedCall_inr,h,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,
    PMF.pure_map,PMF.pure_map]


variable [Fintype Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
theorem real_run (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (E.backend sid k enc key C).run Y ρ =
      E.play (plainReal sid C S) (E.backend sid k enc key C).init.eval Y ρ := by
  apply from_classical
  · constructor <;> intros <;> rfl
  rintro (⟨i,x⟩ | ⟨i,x⟩ | q) e ⟨mem,g⟩ d
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rcases splitC C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rcases splitC C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl
  · change _ = (PMF.pure _).map _
    erw [PMF.pure_map]
    exact closed_schedule E sid g k enc key C q mem e d


/-- Exact initialized global real experiment. Arbitrary coherent calls remain
in the caller; only the honest parties' private read scratch is removed. -/
theorem real_exec {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid C AQ AR LA) (z : List Bool) :
    Quantum.GlobalPort.exec E.setup (E.real sid enc key) A C Z k z =
      E.play (plainReal sid C S) (E.backend sid k enc key C).init.eval
        (joint A C Z k z) ((joint A C Z).init k z) := by
  rw [exec_eq E.setup]
  exact real_run E sid C k enc key _ _

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
