import EchoOT.BatchOT.Global.PassiveExecution
import EchoOT.BatchOT.Global.ReceiverIdealExecution

/-! # Stock passive OT execution on fixed public tables -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveRuntime
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting GlobalLayout
open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Receiver.Rows
open ReceiverRuntime (Schedule)
open ReceiverPhysicalTrigger (StockReg Size)
open ReceiverIdealExecution (Port Reply closedParty closedGate)
open ReceiverActivation (publicView publicView_run)
variable {P : Params} {Sid W Ref α : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev core (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :=
  publicView (stock sid encS H κ)

abbrev Local (H : RowHiding P) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  (Memory H × BatchState P) × DeviceState (Wires.card W) Ref Unit

def fixedCall (sid : Sid) (H : RowHiding P) (g : State P Sid) :
    (q : Port P Sid W) → Local H W Ref → PMF (Reply P Sid W q × Local H W Ref)
  | .inl op,(s,d) => (closedHandler W (.inl op) d).map (fun (r,d') => (r,s,d'))
  | .inr ⟨.inl (.inl (i,x)),_⟩,((m,f),d) =>
      let r := inputStep i x f
      PMF.pure (r.1,(m,r.2),d)
  | .inr ⟨.inl (.inr q),_⟩,((m,f),d) =>
      (ProbOracleComp.runWith (algebraic sid g) (step H q m) f).map
        (fun ((r,m'),f') => (r,(m',f'),d))
  | .inr ⟨.inr .eval,e⟩,(s,d) =>
      (closedHandler W (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) g))⟩) d).map
        (fun (_,d') => ((),s,d'))

def joint (H : RowHiding P) (g : State P Sid) (s : Local H W Ref) :=
  ((s.1,g),zeroExtend s.2 (Size P Sid))

set_option maxHeartbeats 1700000 in
theorem fixedMatch (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (g : State P Sid) (q : Port P Sid W) (s : Local H W Ref) :
    (fixedCall sid H g q s).map (fun (r,t) => (r,joint H g t)) =
      QMachine.closedCall (core sid encS H κ) W Ref q (joint H g s) := by
  rcases s with ⟨⟨m,f⟩,d⟩
  let M := core sid encS H κ
  let d' := zeroExtend d (Size P Sid)
  rcases q with op | ⟨q,e⟩
  · erw [QMachine.closedCall_inl, fixedCall,PMF.map_comp]
    have h := ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op d
    have hu := congrArg (PMF.map (fun p : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      (p.1,((m,f),g),p.2))) h
    rw [PMF.map_comp] at hu
    exact hu
  rcases q with (⟨i,x⟩ | q) | ⟨⟩
  · let r := inputStep i x f
    have hp : ((M.handle (.inl (.inl (i,x)))).run ((m,f),g)) =
        pure (r.1,((m,r.2),g)) := by
      fin_cases i <;> cases x <;> rfl
    erw [closedParty M (.inl (.inl (i,x))) e _ _ r.1 d' hp, fixedCall,PMF.pure_map]
    rfl
  · erw [fixedCall, PMF.map_comp]
    exact (closedSchedule sid encS H κ e q m f g d).symm
  · let U := xorGate (answer (layout P Sid) g)
    let op : QOp W := ⟨_,e,.unitary U⟩
    have hp : ((M.handle (.inr .eval)).run ((m,f),g)) = (do
      WriteExecution.evalOn Function.Embedding.inr U
      pure ((),((m,f),g))) := rfl
    erw [closedGate M (.inr .eval) e (Function.Embedding.refl _) U _ () d' hp,
      fixedCall,PMF.map_comp]
    have h := ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op d
    have hu := congrArg (PMF.map (fun p : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      (p.1,((m,f),g),p.2))) h
    rw [PMF.map_comp] at hu
    exact hu

theorem conditioned (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (g : State P Sid) (Z : ProbOracleComp (Reply P Sid W) α) (s : Local H W Ref) :
    (ProbOracleComp.runWith (fixedCall sid H g) Z s).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall (core sid encS H κ) W Ref) Z (joint H g s)).map Prod.fst :=
  ProbOracleComp.runWith_map_fst_of_invariant _ _ (joint H g) (fun _ => True)
    (by simp) (fun q s _ => fixedMatch sid encS H κ g q s) Z s trivial

private theorem stockInit (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    (core sid encS H κ).init.eval = (independentTables P Sid).eval.bind fun T =>
      (passiveCoins encS H).eval.map (fun c =>
        ((Memory.fresh c,({} : BatchState P)),({tables := T} : State P Sid))) := by
  change (stock sid encS H κ).init.eval = _
  erw [qgExecMachine_init]
  change ((do
      let g ← (fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid
      let ot ← pure ({} : BatchState P)
      let m ← Memory.fresh <$> passiveCoins encS H
      pure ((m,ot),g)) : ProbComp _).eval = _
  simp only [ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_map,PMF.pure_bind,PMF.bind_bind,
    PMF.map,Function.comp_def]

/-- The stock ideal execution with both parties honest, for arbitrary quantum
environments, conditioned only on the independent global bank and private coins. -/
theorem execution_eq (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
      (simulator sid encS H) ∅ Z κ z =
      (independentTables P Sid).eval.bind fun bank =>
        (passiveCoins encS H).eval.bind fun c =>
          (ProbOracleComp.runWith (fixedCall sid H {tables := bank}) (Z κ z)
            ((.fresh c,{}),Z.init κ z)).map Prod.fst := by
  have hr := (publicView_run (stock sid encS H κ) (Z κ z) (Z.init κ z)).symm
  change (core sid encS H κ).run (Z κ z) (Z.init κ z) =
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
      (simulator sid encS H) ∅ Z κ z at hr
  erw [← hr,QMachine.run_eq_closedCall,stockInit]
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext bank
  erw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext c
  exact (conditioned sid encS H κ {tables := bank} (Z κ z) ((.fresh c,{}),Z.init κ z)).symm

end EchoOT.BatchOT.Global.PassiveRuntime
