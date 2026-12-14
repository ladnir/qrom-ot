import EchoOT.BatchOT.Global.ReceiverIdealLocal

/-! # Native ideal OT calls inside a receiver injection -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverLocalDelivery
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FixedTables ReceiverIdealLocal

variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem routed (q : Sim.FQ P) (s : BatchState P) :
    Sim.fStep q s = ReceiverIdeal.idealStep q s := by
  rcases q with ⟨i,x⟩ | b
  · fin_cases i <;> rfl
  · rfl

/-- A private call inside the hosted delayed simulator reaches precisely the
routed OT operation, preserving the caller's entire device. -/
theorem callF (κ : ℕ) (q : NetQ P) (e : ReceiverHost.Label P W q) (g : Sim.FQ P)
    (ot : BatchState P) (d : DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit) :
    ProbOracleComp.runWith (ReceiverHost.dev κ {1} q e) (Sim.callF g) (ot,d) =
      PMF.pure ((ReceiverIdeal.idealStep g ot).1,(ReceiverIdeal.idealStep g ot).2,d) := by
  erw [Sim.callF, ProbOracleComp.runWith_query]
  change ProbOracleComp.runWith (ReceiverHost.below κ {1} e)
    (ProbOracleComp.query (.inr ⟨.inr g,_⟩)) (ot,d) = _
  erw [ProbOracleComp.runWith_query]
  change (ProbOracleComp.runWith (ReceiverHost.placed e)
    (ProbOracleComp.simulate _ ((((Sim.Fq P κ).routeCorrupt {1}).handle (.inr g)).run ot)) d).map _ = _
  rw [Sim.FR_handle,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map,routed]

variable [Nonempty P.Table] [Nonempty P.Offset]

abbrev rep (encS : ProbComp P.EncCoins) (T : Tables P) (m : ReceiverCore.Memory P) :=
  ReceiverCore.withTables encS m T.main T.bind (fun _ => 0)

/-- Full state after an injection in the tabulated delayed controller's
registers. It includes the materialized binding cell in the represented state. -/
def injectResult (encS : ProbComp P.EncCoins) (T : Tables P)
    (d : DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit)
    (x : NetR P × ReceiverCore.Memory P × BatchState P) :=
  ((x.1,rep encS T x.2.1), x.2.2, d)

omit [Nonempty P.Table] [Nonempty P.Offset] in
private theorem coreCall (T : Tables P) (g : Sim.FQ P) (ot : BatchState P) :
    ProbOracleComp.runWith (ReceiverIdeal.algebraic T) (ReceiverCore.ideal g) ot =
      PMF.pure (ReceiverIdeal.idealStep g ot) := by
  rw [ReceiverCore.ideal,ProbOracleComp.runWith_query]
  rfl

set_option maxHeartbeats 1200000 in
/-- Every interactive injection, including a replay or a stall, agrees with the
delayed local simulator on the actual corruption-routed OT. The only private
state forgotten here is the fixed auxiliary table used for opposite tags. -/
theorem inject (encS : ProbComp P.EncCoins) (T : Tables P)
    (s : ReceiverCore.Memory P) (hs : ReceiverCore.valid s) (f : Flight P)
    (κ : ℕ) (q : NetQ P) (e : ReceiverHost.Label P W q) (ot : BatchState P)
    (d : DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit) :
    (ReceiverIdeal.send encS T s ot f).map (injectResult encS T d) =
      ProbOracleComp.runWith (ReceiverHost.dev κ {1} q e)
        (ReceiverCore.delayedSend (rep encS T {s with rOut := some f}) f) (ot,d) := by
  classical
  obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := s
  cases ph <;> cases f
  all_goals simp only [ReceiverCore.valid] at hs
  all_goals try subst pg
  all_goals simp [ReceiverIdeal.send,ReceiverCore.delayedSend,ReceiverCore.readsOpposite,
    rep, ReceiverCore.withTables, ReceiverCore.send, Sim.simSend, Sim.simF5,
    setOpposite,Hidden.hidF, injectResult, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    f4, callF, coreCall, PMF.map_bind, PMF.bind_map, Function.comp_def]
  case wait3.f3 =>
    rw [PMF.map_comp,← PMF.bind_pure_comp]
    rfl
  case wait5.f5 =>
    split <;> simp_all [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      callF,coreCall,injectResult,rep,ReceiverCore.withTables]
    split <;> simp_all [ProbOracleComp.runWith_map,f6,ProbOracleComp.runWith_pure,
      injectResult,rep,ReceiverCore.withTables]

end EchoOT.BatchOT.Global.ReceiverLocalDelivery
