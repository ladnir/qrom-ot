import EchoOT.BatchOT.Global.AuthHonestExecution
import EchoOT.BatchOT.Global.M6SimQPTExplicitPassive
import EchoOT.BatchOT.Global.AuthenticatedForwardHost
import EchoOT.BatchOT.Global.AuthenticatedTables
import EchoOT.BatchOT.Global.ReceiverPhysicalTrigger

/-! # Physical execution of the uncorrupted simulator on the OT endpoint -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting ReceiverBasisRead
open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Receiver.Rows GlobalLayout
open ReceiverPhysicalTrigger (StockReg Size scratch run_closedRead_stock)
open AuthenticatedLayout
open AuthenticatedForward (SetupState)
open ReceiverRuntime (Schedule)
open ReceiverHonestProgram (cells get readValue)
open PassiveRuntime (Actions step Memory)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

open AuthenticatedHonest (physical algebraic)
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

variable [Nonempty P.Table] [Nonempty P.Seed]

abbrev passiveBelowProtocol (sid : Sid) (k : ℕ) :=
  (((AuthenticatedForward.boundProtocol (P := P) sid k ∅).routeCorrupt ∅).shareRight).below
    (ReceiverRuntime.Reg P Sid) (Function.Embedding.refl (StockReg P Sid))

abbrev passiveBelowSetup {W : Type} (k : ℕ) (e : Empty ↪ W) :=
  (nativeSetup P Sid k).below (ReceiverRuntime.Reg P Sid ⊕ Empty)
    (resolve (O := StockReg P Sid) e)

private def liftRuntime (sid : Sid) (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
    Sum.elim (AuthenticatedForward.NetworkL P)
      (Inside (AuthenticatedForward.Access sid ∅) (AuthenticatedForward.LocalL P Sid)) g ↪ ReceiverRuntime.W P Sid)) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
    (Out := OTOutput P.Output) (LP := LP P)
    (NetR := RoutedNetR (OTOutput P.Output) AuthenticatedForward.Reply)
    (GSpec := Stamped (Position Sid 2) (AuthenticatedForward.LocalR P)))
    (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid ∅) q)

def passiveLiftAction (sid : Sid) (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) :=
  ProbOracleComp.simulate (liftRuntime sid) (physical sid ∅ q)

def passiveExecCode {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (Y : ProbOracleComp (Actions P) α) (ot : BatchState P) (g : SetupState P Sid) :=
  ((passiveBelowProtocol sid κ).comp (passiveBelowSetup (P := P) (Sid := Sid) κ e)).runFrom
    (ProbOracleComp.simulate (passiveLiftAction sid) Y) (ot,g)

private theorem execRead {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (h : HashPort) (x : Word (h.inputBits P)) (ot : BatchState P) (g : SetupState P Sid) :
    passiveExecCode sid κ e (ProbOracleComp.query (spec := Actions P) (.inl ⟨h,x⟩)) ot g = (do
      let v ← closedRead (scratch (P := P) (Sid := Sid)) (encode sid h x) (answer (layout P Sid) {tables := unpack g.lookup})
      pure (nativeWord (Sid := Sid) h v,(ot,g))) := by
  rw [← answer_lookup g]
  rfl

private theorem execOT {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (b : OTBackdoor) (ot : BatchState P) (g : SetupState P Sid) :
    passiveExecCode sid κ e (ProbOracleComp.query (spec := Actions P) (.inr b)) ot g =
      pure ((backdoorStep b ot).1,((backdoorStep b ot).2,g)) := by
  cases b <;> rfl

set_option maxHeartbeats 1800000 in
theorem passive_runCode {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (Y : ProbOracleComp (Actions P) α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid)) (passiveExecCode sid κ e Y ot g)
      (zeroExtend ρ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid g) Y ot).map
        (fun (v,f) => ((v,(f,g)),zeroExtend ρ (Size P Sid))) := by
  induction Y using ProbOracleComp.induction generalizing ot with
  | pure v =>
    simp only [passiveExecCode,ProbOracleComp.simulate_pure,Machine.runFrom_pure,ProbOracleComp.runWith_pure,
      PMF.pure_map]
  | sample_bind n next ih =>
    simp only [passiveExecCode,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,
      Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext fun x => ih x ot)
  | query_bind q next ih =>
    have split :
        passiveExecCode sid κ e (ProbOracleComp.query q >>= next) ot g = (do
          let (x,(f,g')) ← passiveExecCode sid κ e (ProbOracleComp.query q) ot g
          passiveExecCode sid κ e (next x) f g') := by
      simp only [passiveExecCode,ProbOracleComp.simulate_bind,Machine.runFrom_bind]
      apply bind_congr
      rintro ⟨_,_,_⟩
      rfl
    rw [split,ProbOracleComp.runWith_bind]
    rcases q with ⟨h,x⟩ | b
    · rw [execRead,ProbOracleComp.runWith_bind,run_closedRead_stock]
      simp only [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        algebraic,PMF.pure_bind,nativeWord_answer]
      apply ih
    · rw [execOT]
      simp only [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        algebraic, PMF.pure_bind]
      exact ih _ _


omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] in
theorem passive_action_eval (sid : Sid) (d : Defaults P) (H : RowHiding P) (c : PassiveCoins H)
    (ot : BatchState P) (g : SetupState P Sid) :
    ProbOracleComp.runWith (algebraic sid g)
      (ProbOracleComp.simulate PassiveRuntime.viewAction (passiveView d H c)) ot =
      let T := unpack g.lookup
      let v := PassiveView.view H c (T sid) ((T sid).challenge (PassiveView.address H c (T sid)))
      PMF.pure (v,ot) := by
  rw [ProbOracleComp.runWith_simulate]
  let old : Programmable.State P Sid := {tables := unpack g.lookup}
  have h := passiveView_eval sid old d H c
  let act := fun q s => ProbOracleComp.runWith (algebraic sid g) (PassiveRuntime.viewAction q) s
  show ProbOracleComp.runWith act _ _ = _
  have hget (port : HashPort) (x : Word (port.inputBits P)) (st : BatchState P) :
      act (.inl ⟨port,x⟩) st =
        PMF.pure (portAnswer (unpack g.lookup sid) port x, st) := by
    simp only [ProbOracleComp.runWith_query,act,PassiveRuntime.viewAction,algebraic]
  have hc (xs : List P.Addr) (D : P.Table) (st : BatchState P) :
      ProbOracleComp.runWith act (cells xs D) st =
        PMF.pure (overlay xs (unpack g.lookup sid).main D, st) := by
    induction xs generalizing D with
    | nil =>
      rw [cells,ProbOracleComp.runWith_pure]
      rfl
    | cons x xs ih =>
      have hh := ReceiverHonestProgram.cells_eval sid old (x :: xs) D
      simp only [cells,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query,hget,PMF.pure_bind,ih]
      simp only [cells,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query,ReceiverPhysicalTrigger.algebraic,
        PMF.pure_bind,ReceiverHonestProgram.cells_eval] at hh
      have hp := congrArg (PMF.map (fun a => (a.1,st))) hh
      simpa only [old,PMF.pure_map] using hp
  have hv {β : Type} (D : P.Table) (A : Finset P.Addr) (B : P.Table → Finset P.Addr)
      (f : P.Table → β) (st : BatchState P) :
      ProbOracleComp.runWith act (readValue D A B f) st =
      (ProbOracleComp.runWith (ReceiverPhysicalTrigger.algebraic sid) (readValue D A B f) old).map
        (fun x => (x.1,st)) := by
    unfold readValue
    simp only [ProbOracleComp.runWith_bind,hc,ReceiverHonestProgram.cells_eval,old,
      PMF.pure_map,PMF.pure_bind,ProbOracleComp.runWith_pure]
  have h' : ProbOracleComp.runWith act (passiveView d H c) ot =
      (ProbOracleComp.runWith (ReceiverPhysicalTrigger.algebraic sid) (passiveView d H c) old).map
        (fun x => (x.1,ot)) := by
    unfold passiveView
    simp only [ProbOracleComp.runWith_bind,hv,PMF.bind_map,
      ReceiverHonestProgram.binding,ReceiverHonestProgram.first,hget,PMF.pure_bind,
      ReceiverHonestProgram.get,ProbOracleComp.runWith_query,ReceiverPhysicalTrigger.algebraic,
      ProbOracleComp.runWith_pure,PMF.pure_map,PMF.map_bind,old]
    simp only [ReceiverHonestProgram.readValue,ProbOracleComp.runWith_bind,
      ReceiverHonestProgram.cells_eval,PMF.pure_bind,ProbOracleComp.runWith_pure]
    simp only [Function.comp_apply]
  rw [h',h,PMF.pure_map]

omit [Session Sid] in
theorem passive_schedule_eval (sid : Sid) (d : Defaults P) (H : RowHiding P)
    (q : Schedule P) (s : Memory H) (ot : BatchState P) (g : SetupState P Sid) :
    ProbOracleComp.runWith (algebraic sid g) (passiveSchedule d H q s) ot =
      ProbOracleComp.runWith (algebraic sid g) (step H q s) ot := by
  rw [← passiveSchedule_chosen]
  cases s with
  | active t => rfl
  | fresh c =>
    unfold passiveSchedule
    simp only [ProbOracleComp.runWith_bind,passive_action_eval,ProbOracleComp.runWith_pure,PMF.pure_bind]

theorem passive_live_schedule_eq {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (k : ℕ) (e : Empty ↪ W) (d : Defaults P) (H : RowHiding P)
    (q : Schedule P) (s : Memory H) (ot : BatchState P) (g : SetupState P Sid)
    (z : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (passiveExecCode sid k e (passiveSchedule d H q s) ot g) (zeroExtend z (Size P Sid)) =
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (passiveExecCode sid k e (step H q s) ot g) (zeroExtend z (Size P Sid)) := by
  rw [passive_runCode,passive_runCode,passive_schedule_eval]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
