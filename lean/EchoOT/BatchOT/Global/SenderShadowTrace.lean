import EchoOT.BatchOT.Global.SenderShadowHost

/-! # Public executions of the eager sender shadow, conditioned on its tape -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderShadowTrace
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderActivations SenderIdealHost SenderSchedule
open SenderRuntimeHybrid (Draw keys StockReg StockState core stop)
open SenderSchedulePhysical (pre post current)
open SenderShadowHost (Stock lift gate overlayGate machine)
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
local notation "size" => addressBits P Sid + answerBits P

abbrev Data (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  (Memory P × BatchState P) × OuterDevice W Ref

def mid (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (cfg : SimConfig P) :
    (q : _) → StateT (Data P W Ref) PMF (ReceiverPublicCaller.Input P Sid W q)
  | .inl op,(st,ρ) => (closedHandler W (.inl op) ρ).map fun (r,ρ') => (r,st,ρ')
  | .inr ⟨.inl (.inl (i,x)),_⟩,((s,ot),ρ) =>
    if i = 0 then PMF.pure (none,(s,ot),ρ) else
    let r := inputStep i x ot
    PMF.pure (r.1,(s,r.2),ρ)
  | .inr ⟨.inl (.inr q),_⟩,((s,ot),ρ) =>
    (schedule cfg ((post sid d n).tables sid) s ot q).eval.map fun r => (r.1.1,(r.1.2,r.2),ρ)
  | .inr ⟨.inr .eval,e⟩,(st,ρ) => (closedHandler W (.inl ⟨_,e,.unitary (xorGate (gate sid d n))⟩) ρ).map
    fun (_,ρ') => ((),st,ρ')

def host (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (x : Data P W Ref) :=
  (lift sid d n x.1.1 x.1.2,zeroExtend x.2 size)

def localState (t : FixedTables.Tables P) (x : Data P W Ref) : SenderWideLaw.Joint P W Ref :=
  ((privateState t x.1.1,x.1.2),x.2)

def valid (d : Draw P Sid) (n : FirstNonce P) (x : Data P W Ref) :=
  x.1.1.n = n ∧ x.1.1.k = d.k

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem keep (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (cfg : SimConfig P)
    (q : _) (st : Data P W Ref) (hs : valid d n st) (r : ReceiverPublicCaller.Input P Sid W q)
    (st' : Data P W Ref) (h : (r,st') ∈ (mid sid d n cfg q st).support) :
    valid d n st' := by
  rcases st with ⟨⟨s,ot⟩,ρ⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · simp only [mid] at h
    obtain ⟨v,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    cases h
    exact hs
  · simp only [mid] at h
    split at h <;> rw [PMF.support_pure,Set.mem_singleton_iff] at h <;> cases h <;> exact hs
  · simp only [mid] at h
    obtain ⟨v,hv,h⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    cases h
    have a := schedule_tape _ _ _ _ _ v hv
    exact ⟨a.1.trans hs.1,a.2.1.trans hs.2⟩
  · simp only [mid] at h
    obtain ⟨v,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    cases h
    exact hs

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem toLocal (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (cfg : SimConfig P)
    (q : _) (st : Data P W Ref) :
    let b := (post sid d n).tables
    (mid sid d n cfg q st).map (Prod.map id (localState (b sid))) =
      SenderWideLaw.call b cfg q (localState (b sid) st) := by
  rcases st with ⟨⟨s,ot⟩,ρ⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · simp only [mid,SenderWideLaw.call,localState,PMF.map_comp]
    rfl
  · by_cases hi : i = 0 <;> simp [mid,SenderWideLaw.call,localState,FS.SenderSim.pollParty,hi]
  · simp only [mid,SenderWideLaw.call,localState,PMF.map_comp]
    rw [← project_schedule,ProbComp.eval_map,PMF.map_comp]
    rfl
  · simp only [mid,SenderWideLaw.call,localState,PMF.map_comp]
    rfl

theorem toHost (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (init : ProbComp (Stock P Sid)) (d : Draw P Sid) (n : FirstNonce P) (q : _) (st : Data P W Ref)
    (hs : valid d n st) :
    (mid sid d n cfg q st).map (Prod.map id (host sid d n)) =
      QMachine.closedCall (machine sid keyS cfg κ init) W Ref q (host sid d n st) := by
  rcases st with ⟨⟨s,ot⟩,ρ⟩
  let M := machine sid keyS cfg κ init
  let mem := lift sid d n s ot
  let ρ' := zeroExtend ρ size
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · simp only [mid,host,PMF.map_comp]
    erw [QMachine.closedCall_inl]
    have hh := congrArg (PMF.map (fun p : QDevice W op × Device P Sid W Ref => (p.1,mem,p.2)))
      (ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op ρ)
    erw [PMF.map_comp] at hh
    exact hh
  · let out := if i = 0 then (none,ot) else inputStep i x ot
    have hm : ((M.handle (.inl (.inl (i,x)))).run mem) = pure (out.1,lift sid d n s out.2) := by
      change (fun y => (y.1,(y.2,mem.2))) <$> (((SenderRuntimeHybrid.stock sid keyS cfg κ).handle
        (.inl (.inl (i,x)))).run mem.1) = _
      rw [SenderRuntimeHybrid.stock_party]
      by_cases hi : i = 0 <;> simp [mem,out,lift,hi]
    have hh := ReceiverIdealExecution.closedParty M (.inl (.inl (i,x))) e mem _ out.1 ρ' hm
    erw [hh]
    by_cases hi : i = 0 <;> simp [mid,hi,host,out,ρ']
  · rw [show (QMachine.closedCall M W Ref (.inr ⟨.inl (.inr q),e⟩) (host sid d n ((s,ot),ρ))) = _
      from SenderShadowHost.network sid keyS cfg κ init d n q e s ot ρ hs.1 hs.2]
    rw [mid,PMF.map_comp]
    rfl
  · let U := xorGate (gate sid d n)
    let op : QOp W := ⟨_,e,.unitary U⟩
    have hm : ((M.handle (.inr .eval)).run mem) = (do
        WriteExecution.evalOn Function.Embedding.inr U
        pure ((),mem)) := by
      change (do WriteExecution.evalOn Function.Embedding.inr (xorGate
                  ((overlayGate sid d n (before s)).getD (answer (layout P Sid) (current sid d n (before s)))))
                 pure ((),mem)) = _
      cases before s <;> rfl
    have hh := ReceiverIdealExecution.closedGate M (.inr .eval) e (Function.Embedding.refl _) U mem () ρ' hm
    simp only [mid,host,PMF.map_comp]
    erw [hh]
    have h := congrArg (PMF.map (fun p : QDevice W op × Device P Sid W Ref => ((),mem,p.2)))
      (ReceiverIndependentProgramming.closedHandler_scratch (O := StockReg P Sid) op ρ)
    erw [PMF.map_comp] at h
    exact h

end EchoOT.BatchOT.Global.SenderShadowTrace
