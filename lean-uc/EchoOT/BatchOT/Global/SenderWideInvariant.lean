import EchoOT.BatchOT.Global.SenderWideLaw
import EchoOT.BatchOT.Global.SenderSetupLaw

/-! The eager simulator's target tables stay fixed as it completes the ideal transfer. -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderWideInvariant
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout CorruptSender
open FS.SenderSim
open SenderSetupLaw (tables)
variable {P : Params} [Nonempty P.OutSeed]

private theorem recv (cfg : SimConfig P) (s : Private P) (f : BatchState P) (m : FS.Message P)
    (x : (Option (FS.Message P) × Private P) × BatchState P)
    (hx : x ∈ (evalRecv cfg s f m).eval.support) : tables x.1.2 = tables s := by
  rcases s with ⟨T,G,H,K,k,ph,out,msg⟩
  cases ph <;> cases m <;> simp only [evalRecv,ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
  all_goals try (cases hx; rfl)
  split at hx
  · simp only [ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hx
    obtain ⟨a,_,rfl⟩ := hx
    cases a <;> rfl
  · simp only [ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
    cases hx
    rfl

private theorem assoc_recv (cfg : SimConfig P) (s : Private P) (f : BatchState P) (m : FS.Message P)
    (x : Option (FS.Message P) × FS.SenderSim.Joint P)
    (hx : x ∈ ((Equiv.prodAssoc _ _ _ <$> evalRecv cfg s f m).eval).support) :
    tables x.2.1 = tables s := by
  simp only [ProbComp.eval_map,PMF.support_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact recv cfg s f m y hy

set_option maxHeartbeats 1500000 in
theorem schedule (cfg : SimConfig P) (q : ReceiverRuntime.Schedule P) (s : FS.SenderSim.Joint P)
    (x : Option (FS.Message P) × FS.SenderSim.Joint P)
    (hx : x ∈ (SenderWideLaw.schedule cfg q s).eval.support) : tables x.2.1 = tables s.1 := by
  cases q with
  | read i =>
    simp only [SenderWideLaw.schedule,ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
    cases hx
    rfl
  | inject i m =>
    simp only [SenderWideLaw.schedule] at hx
    split at hx
    · exact assoc_recv cfg {s.1 with fromSender := some m} s.2 m x hx
    · simp only [ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
      cases hx
      rfl
  | deliver i =>
    simp only [SenderWideLaw.schedule] at hx
    split at hx
    · unfold deliverStep at hx
      split at hx
      · simp only [ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
        cases hx
        rfl
      · exact assoc_recv cfg _ _ _ x hx
      · simp only [ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
        cases hx
        rfl
    · simp only [ProbComp.eval_pure,PMF.mem_support_pure_iff] at hx
      cases hx
      rfl

variable {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
omit [DecidableEq Sid] in
theorem call (bank : Sid → FixedTables.Tables P) (cfg : SimConfig P) (q) (s : SenderWideLaw.Joint P W Ref)
    (r : ReceiverPublicCaller.Input P Sid W q) (t : SenderWideLaw.Joint P W Ref)
    (hx : (r,t) ∈ (SenderWideLaw.call bank cfg q s).support) : tables t.1.1 = tables s.1.1 := by
  rcases s with ⟨s,d⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · simp only [SenderWideLaw.call,PMF.support_map] at hx
    obtain ⟨_,_,he⟩ := hx
    cases he
    rfl
  · simp only [SenderWideLaw.call,PMF.mem_support_pure_iff] at hx
    cases hx
    unfold pollParty
    split <;> rfl
  · simp only [SenderWideLaw.call,PMF.support_map] at hx
    obtain ⟨v,hv,he⟩ := hx
    cases he
    exact schedule cfg q s v hv
  · simp only [SenderWideLaw.call,PMF.support_map] at hx
    obtain ⟨_,_,he⟩ := hx
    cases he
    rfl

end EchoOT.BatchOT.Global.SenderWideInvariant
