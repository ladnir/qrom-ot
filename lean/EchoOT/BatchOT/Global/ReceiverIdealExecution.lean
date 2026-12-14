import EchoOT.BatchOT.Global.ReceiverIdealSteps
import EchoOT.BatchOT.Global.ReceiverRuntimeHybrid
import EchoOT.BatchOT.Global.ReceiverIndependentProgramming

/-! # Full adaptive execution of the tabulated receiver ideal machine -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverIdealExecution

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout
open ReceiverIdeal ReceiverIdealHost ReceiverIdealSteps
open ReceiverRuntime (Schedule)
open ReceiverRuntimeStock (stock StockReg)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]
variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev ExportsL (P : Params) (Sid : Type) [Session Sid] :=
  Sum.elim (Sum.elim (LP P) (fun _ : Schedule P => Empty))
    (PublicLend (addressBits P Sid) (answerBits P))

abbrev ExportsSpec (P : Params) :=
  execSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) ⊕ₒ PublicSpec

abbrev Port (P : Params) (Sid W : Type) [Session Sid] :=
  QOp W ⊕ (Σ q, ExportsL P Sid q ↪ W)

abbrev Reply (P : Params) (Sid W : Type) [Session Sid] := QPorts W (ExportsL P Sid) (ExportsSpec P)

abbrev Local (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  Data P × OuterDevice W Ref

/-- Condition on the base tables without resetting the caller's quantum
state. Classical scheduling evolves the native receiver memory and its
ideal functionality. Direct public queries use the current full bank. -/
def fixedCall (sid : Sid) (encS : ProbComp P.EncCoins) (T : Sid → FixedTables.Tables P) :
    (q : Port P Sid W) → Local P W Ref → PMF (Reply P Sid W q × Local P W Ref)
  | .inl op,(s,d) =>
      (closedHandler W (.inl op) d).map (fun (r,d') => (r,s,d'))
  | .inr ⟨.inl (.inl (i,x)),_⟩,(s,d) =>
      let r := partyStep i x s.2
      PMF.pure (r.1,(s.1,r.2),d)
  | .inr ⟨.inl (.inr q),_⟩,(s,d) =>
      (classical encS (T sid) q s).map (fun (r,s') => (r,s',d))
  | .inr ⟨.inr .eval,e⟩,(s,d) =>
      let g := setupOf T sid s.1.core
      (closedHandler W (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) g))⟩) d).map
        (fun (_,d') => ((),s,d'))

set_option maxHeartbeats 1400000 in
omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem fixedCall_valid (sid : Sid) (encS : ProbComp P.EncCoins) (T : Sid → FixedTables.Tables P)
    (q : Port P Sid W) (s : Local P W Ref) (hs : valid s.1)
    (r : Reply P Sid W q) (s' : Local P W Ref) (h : (r,s') ∈ (fixedCall sid encS T q s).support) :
    valid s'.1 := by
  rcases s with ⟨s,d⟩
  rcases q with op | ⟨q,e⟩
  · simp only [fixedCall] at h
    erw [PMF.support_map] at h
    obtain ⟨a,_,he⟩ := h
    have hstate := congrArg (fun p => p.2.1) he
    rw [← hstate]
    exact hs
  rcases q with (⟨i,x⟩ | q) | ⟨⟩
  · simp only [fixedCall] at h
    rw [PMF.support_pure,Set.mem_singleton_iff] at h
    cases h
    exact hs
  · simp only [fixedCall] at h
    erw [PMF.support_map] at h
    obtain ⟨a,ha,he⟩ := h
    have hstate := congrArg (fun p => p.2.1) he
    rw [← hstate]
    exact schedule_valid encS (T sid) s q hs a ha
  · simp only [fixedCall] at h
    erw [PMF.support_map] at h
    obtain ⟨a,_,he⟩ := h
    have hstate := congrArg (fun p => p.2.1) he
    rw [← hstate]
    exact hs

open ReceiverRuntimeHybrid (core)

theorem closedParty {O I : Type} [Wires O] {LI : I → Type} {R : I → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LI R)
    (i : I) (e : LI i ↪ W) (s t : M.State) (r : R i)
    (d : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = pure (r,t)) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,d) = PMF.pure (r,t,d) := by
  erw [QMachine.closedCall_inr,h,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]

theorem closedGate {O I : Type} [Wires O] {LI : I → Type} {R : I → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LI R)
    (i : I) (e : LI i ↪ W) {k : ℕ} (f : Fin k ↪ LI i) (U : Gate k)
    (s : M.State) (r : R i) (d : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = (do WriteExecution.evalOn (f.trans Function.Embedding.inr) U; pure (r,s))) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,d) =
      (closedHandler (W ⊕ O) (.inl (QOp.map Function.Embedding.inl ⟨k,f.trans e,.unitary U⟩)) d).map
        (fun t => (r,s,t.2)) := by
  erw [QMachine.closedCall_inr,h]
  rw [ProbOracleComp.simulate_bind]
  change PMF.map _ (ProbOracleComp.runWith (closedHandler (W ⊕ O))
    (WriteExecution.evalOn ((f.trans e).trans Function.Embedding.inl) U >>= fun _ => pure (r,s)) d) = _
  erw [ProbOracleComp.runWith_bind,WriteExecution.run_evalOn,PMF.pure_bind,
    ProbOracleComp.runWith_pure,PMF.pure_map,closedHandler_unitary,PMF.pure_map]

abbrev joint (T : Sid → FixedTables.Tables P) (sid : Sid) (s : Local P W Ref) :=
  liftState T sid s.1 s.2

set_option maxHeartbeats 3000000 in
theorem fixedCall_match (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (T : Sid → FixedTables.Tables P) (q : Port P Sid W) (s : Local P W Ref) (hs : valid s.1) :
    (fixedCall sid encS T q s).map (fun (r,t) => (r,joint T sid t)) =
      QMachine.closedCall (core sid encS κ) W Ref q (joint T sid s) := by
  let M := core sid encS κ
  rcases s with ⟨s,d⟩
  let g := setupOf T sid s.1.core
  let d' := zeroExtend d (addressBits P Sid + answerBits P)
  rcases q with op | ⟨q,e⟩
  · change _ = QMachine.closedCall M W Ref (.inl op) ((s,g),d')
    erw [QMachine.closedCall_inl M op ((s,g),d')]
    simp only [fixedCall]
    rw [PMF.map_comp]
    have h := ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op d
    have mid := congrArg (PMF.map (fun p : QDevice W op × Device P Sid W Ref => (p.1,(s,g),p.2))) h
    rw [PMF.map_comp] at mid
    exact mid
  rcases q with (⟨i,x⟩ | q) | ⟨⟩
  · let r := partyStep i x s.2
    have hp : (((M.handle (.inl (.inl (i,x)))).run (s,g))) =
        pure (r.1,((s.1,r.2),g)) := by
      change (((stock sid encS κ).handle (.inl (.inl (i,x)))).run (s,g)) = _
      erw [ReceiverRuntimeStock.stock_party sid encS κ i x (s,g)]
      by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;> simp only [r,ReceiverIdeal.partyStep,hi,ite_true,ite_false] <;> rfl
    have hc := closedParty M (.inl (.inl (i,x))) e (s,g) ((s.1,r.2),g) r.1 d' hp
    change (PMF.pure (r.1,(s.1,r.2),d)).map _ =
      QMachine.closedCall M W Ref (.inr ⟨.inl (.inl (i,x)),e⟩) ((s,g),d')
    erw [hc,PMF.pure_map]
    rfl
  · simp only [fixedCall]
    erw [PMF.map_comp]
    exact (schedule_match sid κ e T encS s q d hs).symm
  · let U := xorGate (answer (layout P Sid) g)
    let op : QOp W := ⟨_,e,.unitary U⟩
    have hp : (((M.handle (.inr .eval)).run (s,g))) = (do
      WriteExecution.evalOn Function.Embedding.inr U
      pure ((),(s,g))) := ReceiverRuntimeStock.stock_public sid encS κ (s,g)
    have hc := closedGate M (.inr .eval) e (Function.Embedding.refl _) U (s,g) () d' hp
    simp only [fixedCall]
    erw [hc,PMF.map_comp]
    have h := ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op d
    have mid := congrArg (PMF.map (fun p : QDevice W op × Device P Sid W Ref => (p.1,(s,g),p.2))) h
    rw [PMF.map_comp] at mid
    exact mid

/-- For every finite adaptive caller, with arbitrary mixed quantum auxiliary
state, the conditioned stock and fully tabulated ideal runs coincide. -/
theorem conditioned_run (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (T : Sid → FixedTables.Tables P) (Z : ProbOracleComp (Reply P Sid W) α)
    (s : Local P W Ref) (hs : valid s.1) :
    (ProbOracleComp.runWith (fixedCall sid encS T) Z s).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall (core sid encS κ) W Ref) Z (joint T sid s)).map Prod.fst :=
  ProbOracleComp.runWith_map_fst_of_invariant _ _ (joint T sid) (valid ∘ Prod.fst)
    (fixedCall_valid sid encS T) (fixedCall_match sid encS κ T) Z s hs


def startMemory (m : ReceiverCore.Memory P) : ReceiverRuntime.Memory P :=
  ⟨{m with phase := .wait1, programmed := none},none⟩

private theorem stock_init (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (core sid encS κ).init.eval = (independentTables P Sid).eval.bind fun T =>
      (ReceiverCore.controller encS).init.eval.map
        (fun m => ((startMemory m,({} : BatchState P)),({tables := T} : State P Sid))) := by
  change (stock sid encS κ).init.eval = _
  rw [ReceiverRuntimeStock.stock_init_eval]
  apply congrArg (PMF.bind _)
  funext T
  simp only [startMemory,ReceiverCore.controller,ProbComp.eval_bind,ProbComp.eval_pure,PMF.map,
    PMF.bind_bind,PMF.pure_bind]
  rfl

/-- The actual independently initialized global execution of the receiver
simulator equals the fully tabulated ideal controller for every environment.
There are no restrictions on its schedule or on the width of its public calls. -/
theorem execution_eq (sid : Sid) (encS : ProbComp P.EncCoins)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    ReceiverRuntime.execution sid encS Z κ z =
      (independentTables P Sid).eval.bind fun T =>
        (ReceiverCore.controller encS).init.eval.bind fun m =>
          (ProbOracleComp.runWith (fixedCall sid encS T) (Z κ z)
            ((startMemory m,{}),Z.init κ z)).map Prod.fst := by
  rw [← ReceiverRuntimeHybrid.core_run sid encS Z κ z,QMachine.run_eq_closedCall,stock_init]
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext T
  erw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext m
  let t : Data P := (startMemory m,{})
  have h : valid t := fun _ => rfl
  have hg : setupOf T sid t.1.core = {tables := T} := setupOf_initial T sid t.1.core rfl
  have hr := (conditioned_run sid encS κ T (Z κ z) (t,Z.init κ z) h).symm
  simp only [joint,liftState,hg] at hr
  exact hr

end EchoOT.BatchOT.Global.ReceiverIdealExecution
