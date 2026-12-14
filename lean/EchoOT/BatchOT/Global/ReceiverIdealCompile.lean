import EchoOT.BatchOT.Global.ReceiverReduced
import EchoOT.BatchOT.Global.ReceiverWideRun

/-! # A global ideal activation on the four local receiver ports -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverIdealCompile
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FS FixedTables Programmable GlobalLayout
open ReceiverReduced (QState)

variable {P : Params} {Sid W Ref α : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private def padded (x : QState (ReceiverIdeal.Data P) W Ref) :
    QState (ReceiverIdeal.Data P) (ReceiverWide.Register P W) Ref := (x.1,ReceiverWide.prepare x.2)

set_option maxHeartbeats 2500000 in
omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem hash (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverIdeal.Data P)
    (st : FS.State P) (ht : FixedTables.ofState st = ReceiverIdeal.currentTables T s.1)
    {a b : ℕ} (R : NativeSequence.Routing P (PhysicalRouting.Wires P a b))
    (e : Fin (a+b) ↪ W) (h : HashPort) (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    ReceiverReduced.act encS T (ReceiverWide.routedHash R e h) (s,ρ) =
      (closedHandler (ReceiverWide.Register P W) (.inl ((NativeSequence.nativeOp R st h).op.map
        (ReceiverWide.placement e))) ρ).map (fun (_,r) => (Sum.inr none,(s,r))) := by
  have hu := (portAnswer_native st h).symm
  rw [ht] at hu
  cases h <;> simp only [ReceiverWide.routedHash,ReceiverReduced.act,ReceiverReduced.xor,
    NativeSequence.nativeOp,HashPort.command] <;> rw [← hu] <;> rfl

set_option maxHeartbeats 2500000 in
omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem evaluation (sid : Sid) (encS : ProbComp P.EncCoins) (base : Sid → Tables P)
    (T : Tables P) (ghost : FS.State P) (s : ReceiverIdeal.Data P)
    (e : Fin (addressBits P Sid + answerBits P) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ReceiverIdealExecution.fixedCall sid encS (Function.update base sid T) (.inr ⟨.inr .eval,e⟩) (s,ρ)).map
        (Prod.map id padded) =
      ProbOracleComp.runWith (ReceiverReduced.act encS T)
        (ReceiverWide.wideQuery (layout P Sid) sid (answer (layout P Sid) {tables := base}) e)
        (padded (s,ρ)) := by
  let now := ReceiverIdealSteps.setupOf (Function.update base sid T) sid s.1.core
  let st := ReceiverHybridSource.readTables ghost (ReceiverIdeal.currentTables T s.1)
  have ht : FixedTables.ofState st = ReceiverIdeal.currentTables T s.1 := rfl
  have hnow : FixedTables.ofState st = now.tables sid := by
    simpa [now,ReceiverIdealSteps.setupOf,ReceiverIdeal.currentTables] using ht
  have hforeign : ∀ j, j ≠ sid → now.tables j = base j := by
    intro j hj
    simp [now,ReceiverIdealSteps.setupOf,Function.update_of_ne hj]
  have he := ReceiverWide.run_wideQuery (ReceiverReduced.act encS T) s st e (layout P Sid) sid
    {tables := base} now hnow hforeign (fun _ _ => rfl) (fun h d => hash encS T s st ht _ e h d) ρ
  change PMF.map (Prod.map id padded)
    ((closedHandler W (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) now))⟩) ρ).map
      (fun (_,d) => ((),s,d))) = _
  erw [closedHandler_unitary,PMF.pure_map,PMF.pure_map]
  exact he.symm

omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- Replacing the independent target bank and padding the caller preserves the
law of every adaptive public execution, including calls before either input. -/
theorem fixed_run (sid : Sid) (encS : ProbComp P.EncCoins) (base : Sid → Tables P)
    (T : Tables P) (ghost : FS.State P) (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (s : ReceiverIdeal.Data P) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (ReceiverIdealExecution.fixedCall sid encS (Function.update base sid T))
        Z (s,ρ)).map Prod.fst =
      (ProbOracleComp.runWith (ReceiverReduced.act encS T) (ReceiverPublicCaller.caller sid base Z)
        (s,ReceiverWide.prepare ρ)).map Prod.fst := by
  unfold ReceiverPublicCaller.caller ReceiverWide.compile ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ padded (fun _ => True) (by simp)
  · rintro (op | ⟨(⟨i,x⟩ | q) | ⟨⟩, e⟩) ⟨u,d⟩ _
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate,
        ProbOracleComp.runWith_query,ReceiverReduced.act,ReceiverIdealExecution.fixedCall,PMF.map_comp]
      have he := congrArg (PMF.map (fun x : QDevice W op × DeviceState
        (Wires.card (ReceiverWide.Register P W)) Ref Unit => (x.1,u,x.2)))
        (ReceiverWide.closedHandler_prepare (P := P) op d)
      simp only [PMF.map_comp] at he
      exact he
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate,
        ProbOracleComp.runWith_query,ReceiverReduced.act,ReceiverIdealExecution.fixedCall,PMF.pure_map]
      rfl
    · cases q <;> simp only [ReceiverPublicCaller.relabelCall,ReceiverPublicCaller.toClassical,
        ProbOracleComp.runWith_query,ReceiverWide.translate,ReceiverWide.classical,
        ProbOracleComp.runWith_bind,ReceiverFSContext.ClassicalQuery.native,ReceiverReduced.act,
        ReceiverIdealExecution.fixedCall,Function.update_self,
        ProbOracleComp.runWith_pure,PMF.map,PMF.bind_bind,Function.comp_apply,PMF.pure_bind] <;> rfl
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate]
      exact evaluation sid encS base T ghost u e d
  · trivial

end EchoOT.BatchOT.Global.ReceiverIdealCompile
