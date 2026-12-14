import EchoOT.BatchOT.Global.ReceiverRealTrace
import EchoOT.BatchOT.Global.ReceiverInitializers
import EchoOT.BatchOT.Global.ReceiverWideRun

/-! The global real endpoint and the local receiver reduction use the same caller law. -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverIndependentProgramming
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev localReal (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :=
  FS.ReceiverExchange.real encS keyS κ

private theorem local_party (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : FS.State P) :
    (((localReal encS keyS κ).handle (.inl (i,x))).run s) =
      pure (FS.party {1} i x s) := by
  fin_cases i <;> rfl

private theorem local_schedule (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : ReceiverFSContext.ClassicalQuery P) (s : FS.State P) :
    (((localReal encS keyS κ).handle (.inr (.inr q.native))).run s) =
      let t := ReceiverFSFaithful.classical q s
      pure (.inr t.1,t.2) := by
  cases q with
  | deliver i => fin_cases i <;> rfl
  | read i => rfl
  | inject i m => fin_cases i <;> rfl

private theorem closed_empty {V : Type} [Wires V] (op : QOp V)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) ρ =
      closedHandler V (.inl op) ρ := by
  have h := closedHandler_scratch (O := Empty) op ρ
  change (closedHandler V (.inl op) ρ).map (fun x => (x.1,zeroExtend x.2 0)) =
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ 0) at h
  rw [zeroExtend_none] at h
  have hmap : (fun x : QDevice V op × DeviceState (Wires.card V) Ref Unit =>
      (x.1,zeroExtend x.2 0)) = id := by
    funext x
    rw [zeroExtend_none]
    rfl
  erw [hmap, PMF.map_id] at h
  exact h.symm

private theorem closed_reference (op : QOp W) (ρ : ReferenceDevice W Ref) :
    closedHandler (W ⊕ ReferenceReg) (.inl (op.map Function.Embedding.inl)) ρ =
      closedHandler W (.inl op) ρ := by
  have h := closedHandler_scratch (O := ReferenceReg) op ρ
  change (closedHandler W (.inl op) ρ).map (fun x => (x.1,zeroExtend x.2 0)) =
    closedHandler (W ⊕ ReferenceReg) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ 0) at h
  rw [zeroExtend_none] at h
  have hmap : (fun x : QDevice W op × DeviceState (Wires.card W) Ref Unit =>
      (x.1,zeroExtend x.2 0)) = id := by
    funext x
    rw [zeroExtend_none]
    rfl
  erw [hmap, PMF.map_id] at h
  exact h.symm
private theorem call_pure_local {O J : Type} [Wires O] {L : J → Type} {R : J → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L R)
    (i : J) (e : L i ↪ W) (s t : M.State) (r : R i)
    (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = pure (r,t)) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,ρ) = PMF.pure (r,t,ρ) := by
  erw [QMachine.closedCall_inr, h, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

abbrev NativeDevice (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit

private def prepared (x : FS.State P × ReferenceDevice W Ref) :
    FS.State P × NativeDevice P W Ref :=
  (x.1,ReceiverWide.prepare (P := P) x.2)

private abbrev wideReal (sid : Sid) (bank : Sid → FixedTables.Tables P) (s : FS.State P) :=
  ReceiverFSFaithful.native (layout P Sid) sid bank s

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq Sid] in
private theorem compiled_device (sid : Sid) (bank : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (op : QOp W) (s : FS.State P) (ρ : ReferenceDevice W Ref) :
    (QMachine.closedCall (wideReal sid bank s₀) W Ref (.inl op) (s,ρ)).map
      (Prod.map id prepared) =
    QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref
      (.inl (op.map Function.Embedding.inl)) (prepared (s,ρ)) := by
  let Mw := wideReal sid bank s₀
  let Ml := localReal encS keyS κ
  erw [QMachine.closedCall_inl Mw, QMachine.closedCall_inl Ml]
  erw [closed_reference op ρ, closed_empty
    (op.map (Function.Embedding.inl : W ↪ ReceiverWide.Register P W)) (ReceiverWide.prepare (P := P) ρ)]
  have h := ReceiverWide.closedHandler_prepare (P := P) op ρ
  have hm := congrArg (PMF.map (fun x : QDevice W op × NativeDevice P W Ref =>
    (x.1,s,x.2))) h
  simp only [PMF.map_comp] at hm ⊢
  exact hm

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq Sid] in
private theorem compiled_party (sid : Sid) (bank : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (p : Fin 2 × BatchInput P) (e : LP P p ↪ W) (s : FS.State P) (ρ : ReferenceDevice W Ref) :
    (QMachine.closedCall (wideReal sid bank s₀) W Ref (.inr ⟨.inl (.inl p),e⟩) (s,ρ)).map
      (Prod.map id prepared) =
    QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref
      (.inr ⟨.inl p,e.trans Function.Embedding.inl⟩) (prepared (s,ρ)) := by
  let Mw := wideReal sid bank s₀
  let Ml := localReal encS keyS κ
  erw [call_pure_local Mw (.inl (.inl p)) e s _ _ ρ rfl, PMF.pure_map,
    call_pure_local Ml (.inl p) (e.trans Function.Embedding.inl) s _ _ _
      (local_party encS keyS κ p.1 p.2 s)]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq Sid] in
private theorem compiled_schedule (sid : Sid) (bank : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : ReceiverFSContext.ClassicalQuery P) (e : Empty ↪ W) (s : FS.State P) (ρ : ReferenceDevice W Ref) :
    (QMachine.closedCall (wideReal sid bank s₀) W Ref (.inr ⟨.inl (.inr q),e⟩) (s,ρ)).map
      (Prod.map id prepared) =
    ProbOracleComp.runWith (QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref)
      (ReceiverWide.classical q) (prepared (s,ρ)) := by
  let Mw := wideReal sid bank s₀
  let Ml := localReal encS keyS κ
  erw [call_pure_local Mw (.inl (.inr q)) e s _ _ ρ rfl, PMF.pure_map]
  unfold ReceiverWide.classical
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    call_pure_local Ml (.inr (.inr q.native)) _ s _ _ _ (local_schedule encS keyS κ q s),
    PMF.pure_bind, ProbOracleComp.runWith_pure]
  rfl
set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem compile_preserve (sid : Sid) (bank : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverFSContext.ExportsL P (addressBits P Sid) (answerBits P) i ↪ W))
    (s : FS.State P × ReferenceDevice W Ref) (hs : FixedTables.ofState s.1 = bank sid)
    (r : ReceiverWide.Source P W (addressBits P Sid) (answerBits P) q)
    (t : FS.State P × ReferenceDevice W Ref)
    (h : (r,t) ∈ (QMachine.closedCall (wideReal sid bank s₀) W Ref q s).support) :
    FixedTables.ofState t.1 = bank sid := by
  rcases s with ⟨s,ρ⟩
  let M := wideReal sid bank s₀
  rcases q with op | ⟨⟨⟨i,x⟩ | q⟩ | p,e⟩
  · erw [QMachine.closedCall_inl M, PMF.support_map] at h
    obtain ⟨_,_,he⟩ := h
    cases he
    exact hs
  · erw [call_pure_local M (.inl (.inl (i,x))) e s _ _ ρ rfl, PMF.mem_support_pure_iff] at h
    cases h
    exact (FixedTables.party_tables _ i x s).trans hs
  · erw [call_pure_local M (.inl (.inr q)) e s _ _ ρ rfl, PMF.mem_support_pure_iff] at h
    cases h
    exact (classical_tables q s).trans hs
  · cases p
    let U := xorGate (answer (layout P Sid) {tables := bank})
    have hn : ((M.handle (.inr .eval)).run s) =
        (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),s)) := rfl
    erw [call_gate M (.inr .eval) e (Function.Embedding.refl _) U s () ρ hn, PMF.support_map] at h
    obtain ⟨_,_,he⟩ := h
    cases he
    exact hs
private theorem local_hash (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (h : HashPort) (s : FS.State P) :
    (((localReal encS keyS κ).handle (.inr (.inr (h.command P)))).run s) = (do
      WriteExecution.evalOn (h.wires P) (xorGate (h.answer P s))
      pure (.inr none,s)) := by
  cases h <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem local_device_normal (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (s : FS.State P) (op : QOp (ReceiverWide.Register P W)) (ρ : NativeDevice P W Ref) :
    QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref (.inl op) (s,ρ) =
      (closedHandler (ReceiverWide.Register P W) (.inl op) ρ).map (fun (v,r) => (v,(s,r))) := by
  let M := localReal encS keyS κ
  erw [QMachine.closedCall_inl M, closed_empty op ρ]
  rfl

private def hashId (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.refl _

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem hashId_wires (h : HashPort) :
    (hashId (P := P) h).trans Function.Embedding.inr = h.wires P := by cases h <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem local_hash_normal (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {a b : ℕ} (R : NativeSequence.Routing P (PhysicalRouting.Wires P a b)) (e : Fin (a+b) ↪ W)
    (s : FS.State P) (h : HashPort) (ρ : NativeDevice P W Ref) :
    QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref
      (ReceiverWide.routedHash R e h) (s,ρ) =
      (closedHandler (ReceiverWide.Register P W)
        (.inl ((NativeSequence.nativeOp R s h).op.map (ReceiverWide.placement e))) ρ).map
          (fun (_,r) => (Sum.inr none,(s,r))) := by
  let M := localReal encS keyS κ
  have hh := local_hash encS keyS κ h s
  rw [← hashId_wires h] at hh
  unfold ReceiverWide.routedHash
  erw [call_gate M (.inr (.inr (h.command P))) ((R.lend h).trans (ReceiverWide.placement e))
    (hashId h) (xorGate (h.answer P s)) s (.inr none) ρ hh]
  let op := (NativeSequence.nativeOp R s h).op.map (ReceiverWide.placement e)
  let f : QDevice (ReceiverWide.Register P W) op × NativeDevice P W Ref →
      FS.ReceiverExchange.OuterRep P × (FS.State P × NativeDevice P W Ref) :=
    fun x => (.inr none,(s,x.2))
  have ho : (⟨_, (hashId h).trans ((R.lend h).trans (ReceiverWide.placement e)),
      .unitary (xorGate (h.answer P s))⟩ : QOp (ReceiverWide.Register P W)) = op := by
    cases h <;> rfl
  exact ho ▸ congrArg (PMF.map f) (closed_empty op ρ)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem compiled_eval (sid : Sid) (base : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (e : Fin (addressBits P Sid + answerBits P) ↪ W)
    (x : FS.State P × ReferenceDevice W Ref)
    (ht : FixedTables.ofState x.1 = (Function.update base sid (FixedTables.ofState s₀)) sid) :
    (QMachine.closedCall (wideReal sid (Function.update base sid (FixedTables.ofState s₀)) s₀)
      W Ref (.inr ⟨.inr .eval,e⟩) x).map (Prod.map id prepared) =
    ProbOracleComp.runWith (QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref)
      (ReceiverWide.wideQuery (layout P Sid) sid (answer (layout P Sid) {tables := base}) e) (prepared x) := by
  rcases x with ⟨s,ρ⟩
  let bank := Function.update base sid (FixedTables.ofState s₀)
  let M := wideReal sid bank s₀
  let N := localReal encS keyS κ
  let L := layout P Sid
  let U := xorGate (answer L {tables := bank})
  have hn : ((M.handle (.inr .eval)).run s) =
      (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),s)) := rfl
  have hforeign : ∀ j, j ≠ sid → ({tables := bank} : State P Sid).tables j =
      ({tables := base} : State P Sid).tables j := by
    intro j hj
    exact Function.update_of_ne hj _ _
  erw [call_gate M (.inr .eval) e (Function.Embedding.refl _) U s () ρ hn,
    closed_reference, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
  have he := ReceiverWide.run_wideQuery (QMachine.closedCall N (ReceiverWide.Register P W) Ref)
    s s e L sid {tables := base} {tables := bank} ht hforeign
    (local_device_normal encS keyS κ s) (fun h σ => local_hash_normal encS keyS κ _ e s h σ) ρ
  exact he.symm
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem fixed_compile_of_evaluate {α : Type}
    (sid : Sid) (base : Sid → FixedTables.Tables P) (s₀ : FS.State P)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (ρ : DeviceState (Wires.card W) Ref Unit)
    (evaluate : ∀ (e : Fin (addressBits P Sid + answerBits P) ↪ W)
      (x : FS.State P × ReferenceDevice W Ref),
      FixedTables.ofState x.1 = (Function.update base sid (FixedTables.ofState s₀)) sid →
      (QMachine.closedCall (wideReal sid (Function.update base sid (FixedTables.ofState s₀)) s₀)
        W Ref (.inr ⟨.inr .eval,e⟩) x).map (Prod.map id prepared) =
      ProbOracleComp.runWith (QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref)
        (ReceiverWide.wideQuery (layout P Sid) sid (answer (layout P Sid) {tables := base}) e) (prepared x)) :
    (wideReal sid (Function.update base sid (FixedTables.ofState s₀)) s₀).run
          (ReceiverPublicCaller.relabel Z) ρ =
      (ProbOracleComp.runWith (QMachine.closedCall (localReal encS keyS κ) (ReceiverWide.Register P W) Ref)
        (ReceiverPublicCaller.caller sid base Z) (s₀,zeroExtend (ReceiverWide.prepare ρ) 0)).map Prod.fst := by
  let bank := Function.update base sid (FixedTables.ofState s₀)
  let M := wideReal sid bank s₀
  let N := localReal encS keyS κ
  have hm : M.init = pure s₀ := by
    change pure (ReceiverHybridSource.readTables s₀ (bank sid)) = pure s₀
    simp [bank, ReceiverHybridSource.readTables, FixedTables.ofState]
  rw [QMachine.run_eq_closedCall, hm, ProbComp.eval_pure, PMF.pure_bind]
  have hs : FixedTables.ofState s₀ = bank sid := by simp [bank]
  have h := ReceiverWide.run_compile (layout P Sid) sid (answer (layout P Sid) {tables := base})
    (QMachine.closedCall M W Ref)
    (QMachine.closedCall N (ReceiverWide.Register P W) Ref)
    prepared (fun x => FixedTables.ofState x.1 = bank sid)
    (compile_preserve sid bank s₀)
    (fun op x _ => by
      rw [ReceiverWide.translate, ProbOracleComp.runWith_query]
      exact compiled_device sid bank s₀ encS keyS κ op x.1 x.2)
    (fun p e x _ => by
      rw [ReceiverWide.translate, ProbOracleComp.runWith_query]
      exact compiled_party sid bank s₀ encS keyS κ p e x.1 x.2)
    (fun q e x _ => compiled_schedule sid bank s₀ encS keyS κ q e x.1 x.2)
    evaluate (ReceiverPublicCaller.relabel Z) (s₀,zeroExtend ρ (Wires.card ReferenceReg)) hs
  have h' := congrArg (PMF.map Prod.fst) h
  simp only [PMF.map_comp] at h'
  change _ = _
  have hzero : zeroExtend ρ (Wires.card ReferenceReg) = ρ := zeroExtend_none ρ
  rw [hzero] at h' ⊢
  rw [zeroExtend_none]
  exact h'
private theorem local_init_run (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (r : RecvCoins P)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool)
    (fixed :
      ∀ (base : Sid → FixedTables.Tables P) (s : FS.State P),
        let bank := Function.update base sid (FixedTables.ofState s)
        (ReceiverFSFaithful.native (layout P Sid) sid bank s).run
            (ReceiverPublicCaller.relabel (Z κ z)) (Z.init κ z) =
        (ProbOracleComp.runWith (QMachine.closedCall (localReal encS keyS κ)
            (ReceiverWide.Register P (Z.Reg κ)) Unit) (ReceiverPublicCaller.caller sid base (Z κ z))
          (s,zeroExtend (ReceiverWide.prepare (Z.init κ z)) 0)).map Prod.fst) :
    execution sid encS Z κ z =
      (independentTables P Sid).eval.bind fun base =>
        (localReal encS keyS κ).run (ReceiverPublicCaller.caller sid base (Z κ z))
          (ReceiverWide.prepare (Z.init κ z)) := by
  rw [execution_eq_native sid encS r, ReceiverInitializers.honest_resample]
  apply congrArg (PMF.bind (independentTables P Sid).eval)
  funext base
  rw [QMachine.run_eq_closedCall]
  exact congrArg (PMF.bind (localReal encS keyS κ).init.eval) (funext (fixed base))

/-- The real global execution has exactly the left-hand caller law used by
the local corrupt-receiver bound. Both laws permit arbitrary adaptive inputs
and coherent queries on the environment's current lent wires. -/
theorem execution_eq_local (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (r : RecvCoins P)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) :
    execution sid encS Z κ z =
      (independentTables P Sid).eval.bind fun base =>
        (FS.ReceiverExchange.real encS keyS κ).run (ReceiverPublicCaller.caller sid base (Z κ z))
          (ReceiverWide.prepare (Z.init κ z)) :=
  local_init_run sid encS keyS r Z κ z fun base s =>
    fixed_compile_of_evaluate sid base s encS keyS κ (Z κ z) (Z.init κ z)
      (compiled_eval sid base s encS keyS κ)

end EchoOT.BatchOT.Global.ReceiverReal
