import EchoOT.BatchOT.Global.AuthHonestNativeReplay
import EchoOT.BatchOT.Global.AuthReceiverReplayCaller
import EchoOT.BatchOT.Global.OTRealCompile
import EchoOT.BatchOT.Global.PassiveWide

/-! # The replay kernels and audited public four-round endpoints -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace EchoOT.BatchOT.Global

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay
open AuthReceiverReplayCaller (LegacyL LegacyR liftStep narrow)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

namespace AuthenticatedReal

def legacyStep (C : Finset (Fin 2)) :
    (j : AuthReceiverReplayCaller.LegacyCommand P) → RealState P Sid → PMF (LegacyR P j × RealState P Sid)
  | .inl (i,x),(s,b) => let r := FS.party C i x s; PMF.pure (r.1,r.2,b)
  | .inr q,(s,b) => let r := OTReal.localStep C q s; PMF.pure (r.1,r.2,b)

omit [Session Sid] [DecidableEq Sid] in
theorem legacyStep_lift (C : Finset (Fin 2)) :
    liftStep (legacyStep (P := P) (Sid := Sid) C) = realOldStep C := by
  funext j s
  rcases s with ⟨s,b⟩
  rcases j with ⟨i,x⟩ | (_ | q)
  · rfl
  · rfl
  · rw [liftStep, legacyStep, PMF.pure_map]
    rfl

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem step_tables (q : Schedule P) (C : Finset (Fin 2)) (s : FS.State P) :
    FixedTables.ofState (OTReal.localStep C q s).2 = FixedTables.ofState s := by
  apply FixedTables.network_tables C (OTReal.toFS q).native
  rw [OTReal.localStep_eq]
  simp

set_option maxHeartbeats 2400000 in
/-- The narrowed replay kernel is the same four-round local real experiment
used by the passive lattice reduction. -/
theorem legacy_run {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (s : FS.State P) (b base : Sid → FixedTables.Tables P) (hbase : ∀ i, i ≠ sid → b i = base i)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank sid)
      (legacyStep C)) Z ((s,b),ρ)).map Prod.fst =
    (ProbOracleComp.runWith (QMachine.closedCall (OTReal.localReal encS keyS k C)
      (ReceiverWide.Register P W) Ref) (ReceiverPublicCaller.caller sid base Z)
      (s, zeroExtend (ReceiverWide.prepare ρ) 0)).map Prod.fst := by
  let initBank := Function.update base sid (FixedTables.ofState s)
  let M := OTReal.native C sid initBank s
  trans M.run (ReceiverPublicCaller.relabel Z) ρ
  swap
  · exact OTReal.fixed_compile sid base s encS keyS k C Z ρ
  rw [QMachine.run_eq_closedCall]
  have hm : M.init = pure s := by
    change pure (ReceiverHybridSource.readTables s (initBank sid)) = pure s
    simp [initBank, ReceiverHybridSource.readTables, FixedTables.ofState]
  rw [hm, ProbComp.eval_pure, PMF.pure_bind, ReceiverPublicCaller.relabel,
    ProbOracleComp.runWith_simulate]
  let rep := fun (x : Runtime W Ref (RealState P Sid)) =>
    (x.1.1, zeroExtend x.2 (Wires.card OTReal.ReferenceReg))
  let h := fun (x : Runtime W Ref (RealState P Sid)) =>
    x.1.2 = b ∧ FixedTables.ofState x.1.1 = FixedTables.ofState s
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ rep h ?_ ?_ Z ((s,b),ρ) ⟨rfl,rfl⟩
  · intro q x hx r x' hm
    obtain ⟨⟨u,b'⟩,d⟩ := x
    rcases q with op | ⟨(⟨i,a⟩ | q) | ⟨⟩,e⟩
    · obtain ⟨⟨v,d'⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      cases he
      exact hx
    · simp only [oldHandler, legacyStep, PMF.pure_map] at hm
      have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact ⟨hx.1, (FixedTables.party_tables C i a u).trans hx.2⟩
    · simp only [oldHandler, legacyStep, PMF.pure_map] at hm
      have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact ⟨hx.1, (step_tables q C u).trans hx.2⟩
    · have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact hx
  · intro q x hx
    obtain ⟨⟨u,b'⟩,d⟩ := x
    rcases q with op | ⟨(⟨i,a⟩ | q) | ⟨⟩,e⟩
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, QMachine.closedCall_inl]
      simp only [oldHandler, PMF.map_comp, Function.comp_def, rep]
      have hc := closedHandler_zeroExtend (P := OTReal.ReferenceReg) op d
      have he := congrArg (PMF.map (fun (r,d') => (r,u,d'))) hc
      simp only [PMF.map_comp, Function.comp_def] at he
      exact he
    · have hp : ((M.handle (.inl (.inl (i,a)))).run u) = pure (FS.party C i a u) := rfl
      erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, QMachine.closedCall_inr,
        hp, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
      simp only [oldHandler, legacyStep, rep, PMF.pure_map]
    · have hq : OTReal.ofClassical (ReceiverPublicCaller.toClassical q) = q := by cases q <;> rfl
      have hp : ((M.handle (.inl (.inr (ReceiverPublicCaller.toClassical q)))).run u) =
          pure (OTReal.localStep C q u) := by
        change pure (OTReal.localStep C (OTReal.ofClassical (ReceiverPublicCaller.toClassical q)) u) = _
        rw [hq]
      erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, QMachine.closedCall_inr,
        hp, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
      simp only [oldHandler, legacyStep, rep, PMF.pure_map]
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query]
      let U := xorGate (Programmable.answer (GlobalLayout.layout P Sid) {tables := initBank})
      have hp : ((M.handle (.inr .eval)).run u) =
          (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),u)) := rfl
      erw [OTReal.call_gate M (.inr .eval) e (Function.Embedding.refl _) U u () _ hp]
      simp only [oldHandler, PMF.pure_map, Function.comp_def, rep]
      have he : bankAnswer (replayBank sid (u,b')) =
          Programmable.answer (GlobalLayout.layout P Sid) {tables := initBank} := by
        rw [show b' = b from hx.1]
        unfold bankAnswer
        rw [answer_lookup]
        change Programmable.answer _ {tables := unpack (readTables (Function.update b sid
          (FixedTables.ofState u)))} = _
        rw [unpack_read, hx.2]
        congr 1
        apply congrArg (fun t : Sid → FixedTables.Tables P => ({tables := t} : Programmable.State P Sid))
        funext i
        by_cases hi : i = sid
        · subst i
          simp [initBank]
        · simp [initBank, Function.update_of_ne hi, hbase i hi]
      rw [he, closedHandler_unitary, PMF.pure_map, trans_inl_wiresEquiv, zeroExtend_evolve_place]
      rfl

end AuthenticatedReal
namespace AuthenticatedHonest

def legacyStep : (j : AuthReceiverReplayCaller.LegacyCommand P) →
    OldState P Sid → PMF (LegacyR P j × OldState P Sid)
  | .inl (i,x),((a,f),b) =>
    let r := inputStep i x f
    PMF.pure (r.1, ((a,r.2),b))
  | .inr q, ((a,f),b) => (PassiveFlat.classical q a f).eval.map fun (v,a',f') => (v, ((a',f'),b))

omit [Session Sid] [DecidableEq Sid] in
theorem legacyStep_lift : liftStep (legacyStep (P := P) (Sid := Sid)) = oldStep := by
  funext j s
  rcases s with ⟨⟨a,f⟩,b⟩
  rcases j with ⟨i,x⟩ | (_ | q)
  · rfl
  · rfl
  · rw [liftStep, legacyStep, oldStep, PMF.map_comp]
    rfl

omit [DecidableEq Sid] in
/-- The narrowed passive replay kernel is the existing passive wide experiment,
including the shared public XOR gate on the same sampled bank. -/
theorem legacy_run {α : Type} (sid : Sid) (k : ℕ)
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (s : PassiveFlat.Data P) (b : Sid → FixedTables.Tables P)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ passiveBank)
      legacyStep) Z ((s,b),ρ)).map Prod.fst =
    (ProbOracleComp.runWith (PassiveFlat.wide sid b) Z (s,ρ)).map Prod.fst := by
  let rep := fun (x : Runtime W Ref (OldState P Sid)) => (x.1.1,x.2)
  let h := fun (x : Runtime W Ref (OldState P Sid)) => x.1.2 = b
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ rep h ?_ ?_ Z ((s,b),ρ) rfl
  · intro q x hx r x' hm
    obtain ⟨⟨⟨a,f⟩,b'⟩,d⟩ := x
    rcases q with op | ⟨(⟨i,y⟩ | q) | ⟨⟩,e⟩
    · obtain ⟨⟨v,d'⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      cases he
      exact hx
    · simp only [oldHandler, legacyStep, PMF.pure_map] at hm
      have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact hx
    · obtain ⟨⟨v,⟨a',f'⟩,b''⟩,ht,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      obtain ⟨⟨v',a'',f''⟩,_,ht'⟩ := (PMF.mem_support_map_iff ..).mp ht
      cases ht'
      cases he
      exact hx
    · have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact hx
  · intro q x hx
    obtain ⟨⟨⟨a,f⟩,b'⟩,d⟩ := x
    rcases q with op | ⟨(⟨i,y⟩ | q) | ⟨⟩,e⟩
    · simp only [oldHandler, PassiveFlat.wide, rep, PMF.map_comp]
      rfl
    · simp only [oldHandler, PassiveFlat.wide, legacyStep, PMF.pure_map, rep]
    · simp only [oldHandler, PassiveFlat.wide, legacyStep, PMF.map_comp, rep]
      rfl
    · simp only [oldHandler, PassiveFlat.wide, PMF.pure_map, closedHandler_unitary, rep]
      have hb : bankAnswer (passiveBank ((a,f),b')) =
          Programmable.answer (GlobalLayout.layout P Sid) {tables := b} := by
        rw [show b' = b from hx]
        unfold bankAnswer
        rw [answer_lookup]
        change Programmable.answer _ {tables := unpack (readTables b)} = _
        rw [unpack_read]
      simp only [Function.comp_apply, hb]

end AuthenticatedHonest
end EchoOT.BatchOT.Global
