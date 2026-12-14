import EchoOT.BatchOT.Global.OTRealStock
import EchoOT.BatchOT.Global.ReceiverRealTrace
import EchoOT.BatchOT.Global.ReceiverPublicCaller
import EchoOT.BatchOT.Global.ReceiverIndependentProgramming

noncomputable section
namespace EchoOT.BatchOT.Global.OTReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverReal ReceiverRealReads ReceiverIndependentProgramming
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.OutSeed] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Input := ReceiverPublicCaller.Input P Sid W
abbrev ReferenceReg := ReceiverFSFaithful.FullReg
abbrev ReferenceDevice (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (W ⊕ ReferenceReg)) Ref Unit

def ofClassical : ReceiverFSContext.ClassicalQuery P → Schedule P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m

abbrev native (C : Finset (Fin 2)) (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (tape : FS.State P) :
    QMachine ReferenceReg (fun _ : Empty => Empty) OracleSpec.empty
      (ReceiverFSContext.ExportsL P (addressBits P Sid) (answerBits P)) (ReceiverFSContext.ExportsSpec P) where
  State := FS.State P
  init := pure (ReceiverHybridSource.readTables tape (bank sid))
  handle
    | .inl (.inl (i,x)) => fun s => pure (FS.party C i x s)
    | .inl (.inr q) => fun s => pure (localStep C (ofClassical q) s)
    | .inr .eval => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) {tables := bank}))
      pure ((),s)

private def referenceCall (C : Finset (Fin 2)) (sid : Sid) (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W)) :
    StateT (FS.State P × ReferenceDevice W Ref) PMF (Input (P := P) (Sid := Sid) (W := W) q) :=
  fun s => ProbOracleComp.runWith (QMachine.closedCall (native C sid bank tape) W Ref)
    (ReceiverPublicCaller.relabelCall q) s

private def transport (bank : Sid → FixedTables.Tables P)
    (x : FS.State P × ReferenceDevice W Ref) :
    ((Unit × Local P) × (Sid → FixedTables.Tables P)) ×
      DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit :=
  ((((),Local.ofFS x.1),bank),zeroExtend x.2 (Wires.card (StockReg P Sid)))

omit [Nonempty P.OutSeed] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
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

omit [Nonempty P.OutSeed] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem classical_tables (C : Finset (Fin 2)) (q : ReceiverFSContext.ClassicalQuery P) (s : FS.State P) :
    FixedTables.ofState (localStep C (ofClassical q) s).2 = FixedTables.ofState s := by
  apply FixedTables.network_tables C (toFS (ofClassical q)).native
  rw [localStep_eq]
  simp

omit [DecidableEq Sid] in
theorem full_party {V : Type} (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (e : LP P (i,x) ↪ V)
    (st : Local P) (bank : Sid → FixedTables.Tables P) :
    ((((fullStock sid encS keyS κ C).host V).handle (.inr ⟨.inl (.inl (i,x)),e⟩)).run (((),st),bank)) =
      pure ((inputs C i x st).1, (((), (inputs C i x st).2),bank)) := by
  by_cases hi : i ∈ C
  · erw [qgExecMachine_host_party_of_mem (hi := hi)]
    simp [inputs,hi,ReceiverReal.adversary]
    rfl
  · erw [qgExecMachine_host_party_of_notMem (hi := hi)]
    dsimp only [fullProtocol,StateT.run]
    generalize inputs C i x st = y
    rcases y with ⟨out,st'⟩
    rfl

omit [DecidableEq Sid] in
theorem full_public (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) (st : Local P) (bank : Sid → FixedTables.Tables P) :
    (((fullStock sid encS keyS κ C).handle (.inr .eval)).run (((),st),bank)) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) {tables := bank}))
      pure ((),(((),st),bank))) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem trace_step (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) (C : Finset (Fin 2))
    (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W))
    (s : FS.State P × ReferenceDevice W Ref)
    (h : FixedTables.ofState s.1 = bank sid) :
    (referenceCall C sid bank tape q s).map (fun (r,t) => (r,transport bank t)) =
      QMachine.closedCall (fullStock sid encS keyS κ C) W Ref q (transport bank s) := by
  rcases s with ⟨s,ρ⟩
  let M := native C sid bank tape
  let S := fullStock sid encS keyS κ C
  rcases q with op | ⟨⟨⟨i,x⟩ | q⟩ | p,e⟩
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, QMachine.closedCall_inl M, QMachine.closedCall_inl S]
    let f := fun x : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      (x.1, (((), Local.ofFS s),bank), x.2)
    have hdev := congrArg (PMF.map f) (device_extend (P := P) (Sid := Sid) op ρ)
    rw [PMF.map_comp] at hdev
    rw [PMF.map_comp]
    exact hdev
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inl (i,x))) e s _ _ ρ rfl]
    unfold QMachine.closedCall
    erw [full_party, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
    rw [inputs_eq]
    rfl
  · unfold referenceCall ReceiverPublicCaller.relabelCall
    erw [ProbOracleComp.runWith_query, call_pure M (.inl (.inr (ReceiverPublicCaller.toClassical q))) e s _ _ ρ rfl, PMF.pure_map]
    have hsame : ofClassical (ReceiverPublicCaller.toClassical q) = q := by cases q <;> rfl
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
    exact (closedCall_network sid encS keyS κ C q e bank s ⟨hm,hb,hh⟩ ρ).symm
  · cases p
    unfold referenceCall ReceiverPublicCaller.relabelCall
    let U := xorGate (answer (layout P Sid) {tables := bank})
    have hn : ((M.handle (.inr .eval)).run s) =
        (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),s)) := rfl
    erw [ProbOracleComp.runWith_query, call_gate M (.inr .eval) e (Function.Embedding.refl _) U s () ρ hn,
      call_gate S (.inr .eval) e (Function.Embedding.refl _) U _ () _ (full_public sid encS keyS κ C _ bank)]
    let op : QOp W := ⟨_, (Function.Embedding.refl _).trans e, .unitary U⟩
    let f := fun x : QDevice W op × DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      ((), (((), Local.ofFS s),bank), x.2)
    have hdev := congrArg (PMF.map f) (device_extend (P := P) (Sid := Sid) op ρ)
    rw [PMF.map_comp] at hdev
    rw [PMF.map_comp]
    exact hdev

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
omit [Nonempty P.OutSeed] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem trace_preserve (C : Finset (Fin 2)) (sid : Sid) (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W))
    (s : FS.State P × ReferenceDevice W Ref)
    (hs : FixedTables.ofState s.1 = bank sid) (r : Input (P := P) (Sid := Sid) q)
    (t : FS.State P × ReferenceDevice W Ref)
    (h : (r,t) ∈ (referenceCall C sid bank tape q s).support) :
    FixedTables.ofState t.1 = bank sid := by
  rcases s with ⟨s,ρ⟩
  let M := native C sid bank tape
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
    exact (classical_tables C (ReceiverPublicCaller.toClassical q) s).trans hs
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
theorem fixed_run (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) (C : Finset (Fin 2))
    (bank : Sid → FixedTables.Tables P) (tape : FS.State P)
    (s : FS.State P) (hs : FixedTables.ofState s = bank sid)
    {α : Type} (Z : ProbOracleComp (Input (P := P) (Sid := Sid) (W := W)) α)
    (ρ : ReferenceDevice W Ref) :
    (ProbOracleComp.runWith (QMachine.closedCall (fullStock sid encS keyS κ C) W Ref) Z
      (transport bank (s,ρ))).map Prod.fst =
    (ProbOracleComp.runWith (QMachine.closedCall (native C sid bank tape) W Ref)
      (ReceiverPublicCaller.relabel Z) (s,ρ)).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_fst_of_invariant (referenceCall C sid bank tape)
    (QMachine.closedCall (fullStock sid encS keyS κ C) W Ref) (transport bank)
    (fun x => FixedTables.ofState x.1 = bank sid)
    (trace_preserve C sid bank tape) (trace_step sid encS keyS κ C bank tape) Z (s,ρ) hs
  unfold ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate]
  exact h.symm

end EchoOT.BatchOT.Global.OTReal
