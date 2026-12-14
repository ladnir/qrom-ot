import EchoOT.BatchOT.Global.PassiveMarked

/-! # Lifting the passive adapter's four port equations to adaptive quantum executions -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EchoOT.BatchOT.Global.PassiveLocalKernel
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open PassiveRuntime (Active Phase)
open ReceiverRuntime (Schedule)
variable {P : Params} {O W Ref α : Type} [Wires O] [Wires W] [Fintype Ref] [DecidableEq Ref]

def query : Schedule P → FS.Query P
  | .deliver i => .deliver i
  | .inject i m => .inject i m
  | .read i => .read i

def addr (h : HashPort) := (h.wires P).trans (Equiv.emptySum Empty (FS.lend P (h.command P))).toEmbedding

variable (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (SenderSim.RL P) (RSpec4 P))
    (rep : Compact.PassiveView P → Option (Phase P) → BatchState P → M.State)
    (v : Compact.PassiveView P) (T : Tables P)

private def place (s : PassiveMarked.St P W Ref) :=
  (rep v s.1.1 s.1.2,zeroExtend s.2 (Wires.card O))

/-- The state after a port may advance even when its only quantum action is an XOR gate. -/
private theorem closed_gate {I : Type} {LI : I → Type} {R : I → Type}
    (N : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LI R)
    (i : I) (e : LI i ↪ W) {k : ℕ} (f : Fin k ↪ LI i) (U : Gate k)
    (s t : N.State) (r : R i) (d : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((N.handle i).run s) = (do WriteExecution.evalOn (f.trans Function.Embedding.inr) U; pure (r,t))) :
    QMachine.closedCall N W Ref (.inr ⟨i,e⟩) (s,d) =
      (closedHandler (W ⊕ O) (.inl (QOp.map Function.Embedding.inl ⟨k,f.trans e,.unitary U⟩)) d).map
        (fun u => (r,t,u.2)) := by
  erw [QMachine.closedCall_inr,h]
  rw [ProbOracleComp.simulate_bind]
  change PMF.map _ (ProbOracleComp.runWith (closedHandler (W ⊕ O))
    (WriteExecution.evalOn ((f.trans e).trans Function.Embedding.inl) U >>= fun _ => pure (r,t)) d) = _
  erw [ProbOracleComp.runWith_bind,WriteExecution.run_evalOn,PMF.pure_bind,
    ProbOracleComp.runWith_pure,PMF.pure_map,closedHandler_unitary,PMF.pure_map]

theorem program
    (party : ∀ i x p f, ((M.handle (.inl (i,x))).run (rep v p f)) =
      pure ((inputStep i x f).1,rep v p (inputStep i x f).2))
    (routed : ∀ i x p f, ((M.handle (.inr (.inl (i,x)))).run (rep v p f)) =
      pure (.inl none,rep v p f))
    (hash : ∀ h p f, ((M.handle (.inr (.inr (h.command P)))).run (rep v p f)) = (do
      WriteExecution.evalOn ((addr (P := P) h).trans Function.Embedding.inr) (xorGate (portAnswer T h))
      pure (.inr none,rep v (some (p.getD .keys)) f)))
    (schedule : ∀ q p f, ((M.handle (.inr (.inr (query q)))).run (rep v p f)) =
      (fun (r,a,f') => (Sum.inr r,rep a.v (some a.phase) f')) <$>
        ProbOracleComp.sample (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f))
    (Y : ProbOracleComp (ReceiverWide.Target P W) α) (ψ : PassiveMarked.Device W Ref) :
    (ProbOracleComp.runWith (QMachine.closedCall M W Ref) Y (rep v none {},zeroExtend ψ (Wires.card O))).map Prod.fst =
      (ProbOracleComp.runWith (PassiveFlat.act T) Y ((⟨v,.keys⟩,{}),ψ)).map Prod.fst := by
  let s₀ : PassiveMarked.St P W Ref := ((none,{}),ψ)
  have hh : (ProbOracleComp.runWith (PassiveMarked.act T v) Y s₀).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall M W Ref) Y (place M rep v s₀)).map Prod.fst := by
    apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (place M rep v) (fun _ => True) (by simp)
    · rintro (op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | q),e⟩) ⟨⟨p,f⟩,d⟩ _
      · erw [PassiveMarked.act,PMF.map_comp,QMachine.closedCall_inl]
        have e := ReceiverIndependentProgramming.closedHandler_scratch (O := O) op d
        have a := congrArg (PMF.map (fun (r,t) => (r,rep v p f,t))) e
        rw [PMF.map_comp] at a
        exact a
      · erw [PassiveMarked.act,PMF.pure_map,ReceiverIdealExecution.closedParty M _ e _ _ _ _ (party i x p f)]
        rfl
      · erw [PassiveMarked.act,PMF.pure_map,ReceiverIdealExecution.closedParty M _ e _ _ _ _ (routed i x p f)]
        rfl
      · have hs (j : Schedule P) (e : SenderSim.RL P (.inr (.inr (query j))) ↪ W) :
            (PassiveMarked.schedule v j p f d).map (fun (r,s') => (r,place M rep v s')) =
              QMachine.closedCall M W Ref (.inr ⟨.inr (.inr (query j)),e⟩) (place M rep v ((p,f),d)) := by
          unfold PassiveMarked.schedule
          erw [QMachine.closedCall_inr,schedule j p f,ProbOracleComp.simulate_map,ProbOracleComp.simulate_sample,
            ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample]
          simp only [PMF.map_comp]
          exact PassiveMarked.schedule_map v j p f
            (fun (r,a,f') => (Sum.inr r,rep a.v (some a.phase) f',zeroExtend d (Wires.card O)))
        have hg (h : HashPort) (e : FS.lend P (h.command P) ↪ W) :
            (PassiveMarked.hash T h e p f d).map (fun (r,s') => (r,place M rep v s')) =
              QMachine.closedCall M W Ref (.inr ⟨.inr (.inr (h.command P)),e⟩) (place M rep v ((p,f),d)) := by
          erw [closed_gate M (.inr (.inr (h.command P))) e (addr h) _ _ _ _ _ (hash h p f),PassiveMarked.hash,PMF.map_comp]
          let op : QOp W := ⟨_,(addr h).trans e,.unitary (xorGate (portAnswer T h))⟩
          have eq := ReceiverIndependentProgramming.closedHandler_scratch (O := O) op d
          have a := congrArg (PMF.map (fun (_,d') => (Sum.inr (α := Option (OTOutput P.Output))
            (none : Option (FS.Message P)),rep v (some (p.getD .keys)) f,d'))) eq
          rw [PMF.map_comp] at a
          exact a
        cases q with
        | deliver i => exact hs (.deliver i) e
        | read i => exact hs (.read i) e
        | inject i m => exact hs (.inject i m) e
        | main => exact hg .main e
        | bind => exact hg .bind e
        | first => exact hg .first e
        | challenge => exact hg .challenge e
    · trivial
  exact hh.symm.trans (PassiveMarked.forget T v Y s₀)

end EchoOT.BatchOT.Global.PassiveLocalKernel
