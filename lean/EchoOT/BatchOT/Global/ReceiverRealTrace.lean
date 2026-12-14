import EchoOT.BatchOT.Global.ReceiverRealRun
import EchoOT.BatchOT.Global.ReceiverPublicCaller
import EchoOT.BatchOT.Global.ReceiverIndependentProgramming

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverRealReads ReceiverIndependentProgramming
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Input := ReceiverPublicCaller.Input P Sid W
abbrev ReferenceReg := ReceiverFSFaithful.FullReg
abbrev ReferenceDevice (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (W ⊕ ReferenceReg)) Ref Unit

private abbrev reference (sid : Sid) (bank : Sid → FixedTables.Tables P) (tape : FS.State P) :=
  ReceiverFSFaithful.native (layout P Sid) sid bank tape

private def referenceCall (sid : Sid) (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W)) :
    StateT (FS.State P × ReferenceDevice W Ref) PMF (Input (P := P) (Sid := Sid) (W := W) q) :=
  fun s => ProbOracleComp.runWith (QMachine.closedCall (reference sid bank tape) W Ref)
    (ReceiverPublicCaller.relabelCall q) s

private def transport (bank : Sid → FixedTables.Tables P)
    (x : FS.State P × ReferenceDevice W Ref) :
    ((Unit × Memory P) × (Sid → FixedTables.Tables P)) ×
      DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit :=
  ((((),Memory.ofFS x.1),bank),zeroExtend x.2 (Wires.card (StockReg P Sid)))

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem device_extend (op : QOp W) (ρ : ReferenceDevice W Ref) :
    (closedHandler (W ⊕ ReferenceReg) (.inl (op.map Function.Embedding.inl)) ρ).map
        (fun (r,σ) => (r,zeroExtend σ (Wires.card (StockReg P Sid)))) =
      closedHandler (W ⊕ StockReg P Sid) (.inl (op.map Function.Embedding.inl))
        (zeroExtend ρ (Wires.card (StockReg P Sid))) := by
  have h₀ := closedHandler_scratch (O := ReferenceReg) op ρ
  have h' : closedHandler (W ⊕ ReferenceReg) (.inl (op.map Function.Embedding.inl)) ρ =
      closedHandler W (.inl op) ρ := by
    have h₀' : (closedHandler W (.inl op) ρ).map (fun (r,σ) => (r,zeroExtend σ 0)) =
        closedHandler (W ⊕ ReferenceReg) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ 0) := h₀
    rw [zeroExtend_none] at h₀'
    have hm : (fun (x : QDevice W op × ReferenceDevice W Ref) => (x.1,zeroExtend x.2 0)) = id := by
      funext x
      rw [zeroExtend_none]
      rfl
    erw [hm, PMF.map_id] at h₀'
    exact h₀'.symm
  rw [h']
  exact closedHandler_scratch (O := StockReg P Sid) op ρ

theorem call_gate {O J : Type} [Wires O] {L : J → Type} {R : J → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L R)
    (i : J) (e : L i ↪ W) {k : ℕ} (f : Fin k ↪ L i) (U : Gate k)
    (s : M.State) (r : R i) (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = (do WriteExecution.evalOn (f.trans Function.Embedding.inr) U; pure (r,s))) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,ρ) =
      (closedHandler (W ⊕ O) (.inl (QOp.map Function.Embedding.inl ⟨k,f.trans e,.unitary U⟩)) ρ).map
        (fun t => (r,s,t.2)) := by
  erw [QMachine.closedCall_inr, h]
  rw [ProbOracleComp.simulate_bind]
  change PMF.map _ (ProbOracleComp.runWith (closedHandler (W ⊕ O))
    (WriteExecution.evalOn ((f.trans e).trans Function.Embedding.inl) U >>= fun _ => pure (r,s)) ρ) = _
  erw [ProbOracleComp.runWith_bind,WriteExecution.run_evalOn,PMF.pure_bind,
    ProbOracleComp.runWith_pure,PMF.pure_map,closedHandler_unitary,PMF.pure_map]

private theorem call_pure {O J : Type} [Wires O] {L : J → Type} {R : J → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L R)
    (i : J) (e : L i ↪ W) (s t : M.State) (r : R i)
    (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = pure (r,t)) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,ρ) = PMF.pure (r,t,ρ) := by
  erw [QMachine.closedCall_inr, h, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem classical_tables (q : ReceiverFSContext.ClassicalQuery P) (s : FS.State P) :
    FixedTables.ofState (ReceiverFSFaithful.classical q s).2 = FixedTables.ofState s := by
  cases q with
  | deliver i => fin_cases i <;> first | rfl | exact FixedTables.senderStep_tables s
  | read i => rfl
  | inject i m =>
    fin_cases i
    · rfl
    · exact FixedTables.senderStep_tables {s with fromReceiver := some m}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem trace_step (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W))
    (s : FS.State P × ReferenceDevice W Ref)
    (h : FixedTables.ofState s.1 = bank sid) :
    (referenceCall sid bank tape q s).map (fun (r,t) => (r,transport bank t)) =
      QMachine.closedCall (stock sid encS κ) W Ref q (transport bank s) := by
  rcases s with ⟨s,ρ⟩
  let M := reference sid bank tape
  let S := stock sid encS κ
  rcases q with op | ⟨⟨⟨i,x⟩ | q⟩ | p,e⟩
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, QMachine.closedCall_inl M, QMachine.closedCall_inl S]
    let f := fun x : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      (x.1, (((), Memory.ofFS s),bank), x.2)
    have hdev := congrArg (PMF.map f) (device_extend (P := P) (Sid := Sid) op ρ)
    rw [PMF.map_comp] at hdev
    rw [PMF.map_comp]
    exact hdev
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inl (i,x))) e s _ _ ρ rfl]
    unfold QMachine.closedCall
    erw [stock_party, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
    rw [party_eq]
    rfl
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inr (ReceiverPublicCaller.toClassical q))) e s _ _ ρ rfl, PMF.pure_map]
    have hsame : ReceiverPublicCaller.toClassical q = toClassical q := by cases q <;> rfl
    rw [hsame]
    have hm := congrArg FixedTables.Tables.main h
    have hb := congrArg FixedTables.Tables.bind h
    have hh : s.H = ⟨(bank sid).first,(bank sid).challenge⟩ := by
      cases hH : s.H with
      | mk f c =>
        congr 1
        · have hf : s.H.first = (bank sid).first := congrArg FixedTables.Tables.first h
          simpa only [hH] using hf
        · have hc : s.H.challenge = (bank sid).challenge := congrArg FixedTables.Tables.challenge h
          simpa only [hH] using hc
    exact (closedCall_schedule sid encS κ q e bank s hm hb hh ρ).symm
  · cases p
    unfold referenceCall ReceiverPublicCaller.relabelCall
    let U := xorGate (answer (layout P Sid) {tables := bank})
    have hn : ((M.handle (.inr .eval)).run s) =
        (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),s)) := rfl
    erw [ProbOracleComp.runWith_query, call_gate M (.inr .eval) e (Function.Embedding.refl _) U s () ρ hn,
      call_gate S (.inr .eval) e (Function.Embedding.refl _) U _ () _ (stock_public sid encS κ _ bank)]
    let op : QOp W := ⟨_, (Function.Embedding.refl _).trans e, .unitary U⟩
    let f := fun x : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      ((), (((), Memory.ofFS s),bank), x.2)
    have hdev := congrArg (PMF.map f) (device_extend (P := P) (Sid := Sid) op ρ)
    rw [PMF.map_comp] at hdev
    rw [PMF.map_comp]
    exact hdev

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem trace_preserve (sid : Sid) (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W))
    (s : FS.State P × ReferenceDevice W Ref)
    (hs : FixedTables.ofState s.1 = bank sid) (r : Input (P := P) (Sid := Sid) q)
    (t : FS.State P × ReferenceDevice W Ref)
    (h : (r,t) ∈ (referenceCall sid bank tape q s).support) :
    FixedTables.ofState t.1 = bank sid := by
  rcases s with ⟨s,ρ⟩
  let M := reference sid bank tape
  rcases q with op | ⟨⟨⟨i,x⟩ | q⟩ | p,e⟩
  · unfold referenceCall ReceiverPublicCaller.relabelCall at h
    erw [ProbOracleComp.runWith_query, QMachine.closedCall_inl M, PMF.support_map] at h
    obtain ⟨_,_,he⟩ := h
    cases he
    exact hs
  · unfold referenceCall ReceiverPublicCaller.relabelCall at h
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inl (i,x))) e s _ _ ρ rfl,
      PMF.mem_support_pure_iff] at h
    cases h
    exact (FixedTables.party_tables _ i x s).trans hs
  · unfold referenceCall ReceiverPublicCaller.relabelCall at h
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inr (ReceiverPublicCaller.toClassical q))) e s _ _ ρ rfl,
      PMF.mem_support_pure_iff] at h
    cases h
    exact (classical_tables (ReceiverPublicCaller.toClassical q) s).trans hs
  · cases p
    unfold referenceCall ReceiverPublicCaller.relabelCall at h
    let U := xorGate (answer (layout P Sid) {tables := bank})
    have hn : ((M.handle (.inr .eval)).run s) =
        (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),s)) := rfl
    erw [ProbOracleComp.runWith_query, call_gate M (.inr .eval) e (Function.Embedding.refl _) U s () ρ hn,
      PMF.support_map] at h
    obtain ⟨_,_,he⟩ := h
    cases he
    exact hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem fixed_run (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (s : FS.State P) (hs : FixedTables.ofState s = bank sid)
    {α : Type} (Z : ProbOracleComp (Input (P := P) (Sid := Sid) (W := W)) α)
    (ρ : ReferenceDevice W Ref) :
    (ProbOracleComp.runWith (QMachine.closedCall (stock sid encS κ) W Ref) Z
      (transport bank (s,ρ))).map Prod.fst =
    (ProbOracleComp.runWith (QMachine.closedCall (reference sid bank tape) W Ref)
      (ReceiverPublicCaller.relabel Z) (s,ρ)).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_fst_of_invariant (referenceCall sid bank tape)
    (QMachine.closedCall (stock sid encS κ) W Ref) (transport bank)
    (fun x => FixedTables.ofState x.1 = bank sid)
    (trace_preserve sid bank tape) (trace_step sid encS κ bank tape) Z (s,ρ) hs
  unfold ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem execution_eq_native (sid : Sid) (encS : ProbComp P.EncCoins) (r : RecvCoins P)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) :
    execution sid encS Z κ z =
      (independentTables P Sid).eval.bind fun bank =>
        (sendCoinsS P encS).eval.bind fun c =>
          (ReceiverFSFaithful.native (layout P Sid) sid bank
            (ReceiverFSFaithful.initialState (bank sid) r c)).run
            (ReceiverPublicCaller.relabel (Z κ z)) (Z.init κ z) := by
  unfold execution qgExec
  change (stock sid encS κ).run (Z κ z) (Z.init κ z) = _
  rw [QMachine.run_eq_closedCall, stock_init_eval, PMF.bind_bind]
  apply congrArg (PMF.bind (independentTables P Sid).eval)
  funext bank
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (sendCoinsS P encS).eval)
  funext c
  rw [PMF.pure_bind]
  let s := ReceiverFSFaithful.initialState (bank sid) r c
  let N := reference sid bank s
  change _ = N.run (ReceiverPublicCaller.relabel (Z κ z)) (Z.init κ z)
  rw [QMachine.run_eq_closedCall]
  have hi : N.init = pure s := rfl
  rw [hi, ProbComp.eval_pure, PMF.pure_bind]
  have h := fixed_run sid encS κ bank s s (by rfl) (Z κ z)
    (zeroExtend (Z.init κ z) (Wires.card ReferenceReg))
  have h0 : zeroExtend (Z.init κ z) (Wires.card ReferenceReg) = Z.init κ z := zeroExtend_none _
  rw [h0] at h ⊢
  exact h

end EchoOT.BatchOT.Global.ReceiverReal
