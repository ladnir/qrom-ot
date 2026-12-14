module

public import QromOT.Security.OracleSimulation.ReceiverCore
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-! # Reachable packet-hash state of the compact receiver simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset]

/-- No packet hash has been programmed before flight four. -/
def valid (s : Memory P) : Prop :=
  match s.phase with
  | .wait1 | .wait3 _ => s.programmed = none
  | .wait5 | .done _ => True

private theorem send_valid {V : Type} (encS : ProbComp P.EncCoins) (s : Memory P) (m : Flight P)
    (hs : valid s) {x : NetR P × Memory P} (hx : x ∈ OracleComp.support (send (V := V) encS s m)) :
    valid x.2 := by
  obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := s
  cases ph <;> cases m <;> try (obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs)
  · obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    trivial
  · obtain ⟨st,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    split at hx
    · obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨o,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      split at hx
      · obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
        trivial
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- Every network and ideal operation preserves the phase condition, over any imported
backend and every response to the functionality. -/
theorem controller_valid (encS : ProbComp P.EncCoins) : (controller encS).Preserves valid := by
  apply QMachine.Preserves.of_support
  rintro (p | q) s hs x hx
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
  cases q with
  | deliver i =>
    simp only [controller, StateT.run, net] at hx
    split at hx
    · split at hx
      · obtain ⟨_,h,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact send_valid _ _ _ hs h
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
  | read i => obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
  | inject i m =>
    simp only [controller, StateT.run, net] at hx
    split at hx
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
    · obtain ⟨_,h,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact send_valid _ {s with rOut := some m} _ hs h
  | ro g =>
    cases g with
    | mainQuery =>
      obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
    | bindQuery =>
      simp only [controller, StateT.run, net] at hx
      split at hx
      · obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs
      · obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
        obtain ⟨_,_,hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hs

theorem simRt_valid (encS : ProbComp P.EncCoins) :
    (simRt encS).Preserves (fun s => valid s.1) :=
  (controller_valid encS).comp _

theorem simRt_init_valid (encS : ProbComp P.EncCoins) {s : (simRt encS).State}
    (h : s ∈ (simRt encS).init.eval.support) : valid s.1 := by
  have hi : s.1 ∈ (controller encS).init.eval.support :=
    QMachine.mem_support_comp_init_fst (controller encS) _ h
  simp only [controller, ProbComp.eval_bind, ProbComp.eval_pure] at hi
  iterate 6
    obtain ⟨_,_,hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
  rw [(PMF.mem_support_pure_iff _ _).mp hi]
  rfl

end QromOT.BatchOTq.Compact.ReceiverCore
