import EchoOT.BatchOT.Global.PassiveFlat

/-! # Removing delayed preparation from the passive global execution -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveFlat
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact FixedTables Programmable GlobalLayout
open EchoOT.BatchOTq.Passive Receiver.Rows
open PassiveRuntime (Active Phase Memory)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

def canonical (H : RowHiding P) (T : Tables P) (c : PassiveCoins H) : Active P :=
  {v := PassiveView.view H c T (T.challenge (PassiveView.address H c T))}

def prepare (H : RowHiding P) (T : Tables P) : Memory H → Active P
  | .fresh c => canonical H T c
  | .active a => a

private def busy (bank : Sid → Tables P) : State P Sid :=
  { tables := bank, registered := fun _ => some .receiver }

omit [Session Sid] in
private theorem evalViewLift {α : Type} (sid : Sid) (bank : Sid → Tables P)
    (Y : ReceiverHonestProgram.Code P α) (f : BatchState P) :
    ProbOracleComp.runWith (PassiveRuntime.algebraic sid {tables := bank})
      (ProbOracleComp.simulate PassiveRuntime.viewAction Y) f =
    (ProbOracleComp.runWith (ReceiverPhysicalTrigger.algebraic sid) Y (busy bank)).map
      (fun x => (x.1,f)) := by
  induction Y using ProbOracleComp.induction with
  | pure v => simp only [ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample,PMF.map_bind,PMF.bind_map]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext ih)
  | query_bind q next ih =>
    rcases q with ⟨h,x⟩ | req
    · simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,PassiveRuntime.viewAction,
        ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PassiveRuntime.algebraic,
        ReceiverPhysicalTrigger.algebraic,PMF.pure_bind]
      apply ih
    · simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,PassiveRuntime.viewAction,
        ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        ReceiverPhysicalTrigger.algebraic,installFresh_duplicate (busy bank) sid (.receiver req.1 req.2) (by rfl),
        PMF.pure_bind]
      exact ih false

omit [Session Sid] [DecidableEq Sid] in
theorem evalAdvance (sid : Sid) (g : State P Sid) (q : ReceiverRuntime.Schedule P)
    (s : Active P) (f : BatchState P) :
    ProbOracleComp.runWith (PassiveRuntime.algebraic sid g) (PassiveRuntime.advance q s) f =
      (classical q s f).eval.map (fun (v,s',f') => ((v,s'),f')) := by
  rcases s with ⟨v,p⟩
  cases q with
  | read i | inject i _ => simp [PassiveRuntime.advance,classical]
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl <;> cases p <;>
      simp [PassiveRuntime.advance,classical,PassiveRuntime.back,PassiveRuntime.algebraic,backdoorStep,
        output,PassiveRuntime.emit,ProbOracleComp.runWith_bind]
    all_goals split <;> simp_all [PMF.map_comp,Function.comp_def]

variable [Nonempty P.Seed] [Nonempty P.Table]
omit [Session Sid] in
theorem evalStep (sid : Sid) (bank : Sid → Tables P) (H : RowHiding P)
    (q : ReceiverRuntime.Schedule P) (s : Memory H) (f : BatchState P) :
    ProbOracleComp.runWith (PassiveRuntime.algebraic sid {tables := bank}) (PassiveRuntime.step H q s) f =
      (classical q (prepare H (bank sid) s) f).eval.map
        (fun (y,a,t) => ((y,Memory.active a),t)) := by
  cases s with
  | active a =>
    simp only [PassiveRuntime.step,pure_bind,prepare,ProbOracleComp.runWith_bind,
      evalAdvance,ProbOracleComp.runWith_pure,PMF.map,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  | fresh c =>
    simp only [PassiveRuntime.step,ProbOracleComp.runWith_bind,evalViewLift,PassiveView.readView_eval,
      PMF.pure_map,ProbOracleComp.runWith_pure,PMF.pure_bind,prepare,canonical]
    rw [evalAdvance,PMF.bind_map]
    rfl

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
private def erase (H : RowHiding P) (T : Tables P) (s : PassiveRuntime.Local H W Ref) :=
  ((prepare H T s.1.1,s.1.2),s.2)

theorem flat_run (sid : Sid) (H : RowHiding P) (bank : Sid → Tables P)
    (Z : ProbOracleComp (ReceiverIdealExecution.Reply P Sid W) α) (s : PassiveRuntime.Local H W Ref) :
    (ProbOracleComp.runWith (PassiveRuntime.fixedCall sid H {tables := bank}) Z s).map Prod.fst =
    (ProbOracleComp.runWith (wide sid bank) Z (erase H (bank sid) s)).map Prod.fst := by
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (erase H (bank sid)) (fun _ => True) (by simp) _ Z s trivial
  rintro (op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩) ⟨⟨m,f⟩,d⟩ _
  · simp only [PassiveRuntime.fixedCall,wide,PMF.map_comp,erase]
    rfl
  · simp only [PassiveRuntime.fixedCall,wide,PMF.pure_map,erase]
  · simp only [PassiveRuntime.fixedCall,wide,evalStep,PMF.map_comp,erase,prepare]
    rfl
  · simp only [PassiveRuntime.fixedCall,wide,PMF.map_comp,erase]
    rfl

end EchoOT.BatchOT.Global.PassiveFlat
