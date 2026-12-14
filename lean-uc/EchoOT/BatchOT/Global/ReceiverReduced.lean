import EchoOT.BatchOT.Global.ReceiverLocalPorts
import EchoOT.BatchOT.Global.ReceiverIdealExecution

/-! # Local four-port semantics of a fixed-table ideal receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverReduced
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FixedTables FS FS.ReceiverExchange
open ReceiverRuntime (Schedule)

variable {P : Params} {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Offset]

abbrev QState (P V Ref : Type) [Wires V] [Fintype Ref] [DecidableEq Ref] :=
  P × DeviceState (Wires.card V) Ref Unit

def xor (s : ReceiverIdeal.Data P) (d : DeviceState (Wires.card V) Ref Unit)
    (T : Tables P) (h : HashPort) (e : FS.lend P (h.command P) ↪ V) :
    PMF (OuterRep P × QState (ReceiverIdeal.Data P) V Ref) :=
  let w := (h.wires P).trans ((Equiv.emptySum Empty _).toEmbedding.trans e)
  let U := xorGate (Programmable.portAnswer (ReceiverIdeal.currentTables T s.1) h)
  (closedHandler V (.inl ⟨_,w,.unitary U⟩) d).map fun (_,d') => (.inr none,s,d')

def act (encS : ProbComp P.EncCoins) (T : Tables P) :
    (q : QOp V ⊕ (Σ i, SenderSim.RL P i ↪ V)) →
      StateT (QState (ReceiverIdeal.Data P) V Ref) PMF (ReceiverWide.Target P V q)
  | .inl op,(s,d) => (closedHandler V (.inl op) d).map fun (r,d') => (r,s,d')
  | .inr ⟨.inl (i,x),_⟩,(s,d) =>
    let (r,u) := ReceiverIdeal.partyStep i x s.2
    PMF.pure (r,(s.1,u),d)
  | .inr ⟨.inr (.inl _),_⟩,(s,d) => PMF.pure (.inl none,s,d)
  | .inr ⟨.inr (.inr (.deliver i)),_⟩,(s,d) =>
    (ReceiverIdeal.classical encS T (.deliver i) s).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr (.read i)),_⟩,(s,d) =>
    (ReceiverIdeal.classical encS T (.read i) s).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr (.inject i m)),_⟩,(s,d) =>
    (ReceiverIdeal.classical encS T (.inject i m) s).map fun (r,u) => (.inr r,u,d)
  | .inr ⟨.inr (.inr .main),e⟩,(s,d) => xor s d T .main e
  | .inr ⟨.inr (.inr .bind),e⟩,(s,d) => xor s d T .bind e
  | .inr ⟨.inr (.inr .first),e⟩,(s,d) => xor s d T .first e
  | .inr ⟨.inr (.inr .challenge),e⟩,(s,d) => xor s d T .challenge e

/-- Even an out-of-order injection preserves the delayed simulator's stronger
invariant, which includes the internal wait-for-challenge phase. -/
theorem send_valid (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverCore.Memory P)
    (ot : BatchState P) (m : Flight P) (hs : ReceiverCore.valid s)
    (x : NetR P × ReceiverCore.Memory P × BatchState P)
    (hx : x ∈ (ReceiverIdeal.send encS T s ot m).support) : ReceiverCore.valid x.2.1 := by
  obtain ⟨⟨⟨a,b⟩,c⟩,h,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hh := ProbOracleComp.mem_support_of_mem (ReceiverIdeal.algebraic T) h
  obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := s
  cases ph <;> cases m <;> simp only [ReceiverCore.send] at hh
  all_goals try (obtain he := OracleComp.eq_of_mem_supportWith_pure hh; cases he; exact hs)
  case wait3.f3 =>
    obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
    obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
    cases OracleComp.eq_of_mem_supportWith_pure hh
    trivial
  case wait5.f5 =>
    obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
    split at hh
    · obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
      obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
      obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
      split at hh
      · obtain ⟨_,_,hh⟩ := OracleComp.mem_supportWith_bind_iff.mp hh
        cases OracleComp.eq_of_mem_supportWith_pure hh
        trivial
      · cases OracleComp.eq_of_mem_supportWith_pure hh; trivial
    · cases OracleComp.eq_of_mem_supportWith_pure hh; trivial

theorem process_valid (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverCore.Memory P)
    (ot : BatchState P) (m : FS.Message P) (hs : ReceiverCore.valid s)
    (x : Option (FS.Message P) × ReceiverCore.Memory P × BatchState P)
    (hx : x ∈ (ReceiverIdeal.process encS T s ot m).support) : ReceiverCore.valid x.2.1 := by
  rw [ReceiverIdeal.process,PMF.mem_support_bind_iff] at hx
  obtain ⟨⟨r,u,b⟩,hy,hz⟩ := hx
  have hu := send_valid encS T s ot (encode m) hs _ hy
  dsimp only at hz
  cases m <;> cases r <;> try cases ‹Flight P›
  all_goals try (rw [PMF.support_pure,Set.mem_singleton_iff] at hz; cases hz; exact hu)
  obtain ⟨⟨_,_,_⟩,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact send_valid encS T u b _ hu _ hx

theorem schedule_valid (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverIdeal.Data P)
    (q : Schedule P) (hs : ReceiverCore.valid s.1.core) (x) (hx : x ∈ (ReceiverIdeal.classical encS T q s).support) :
    ReceiverCore.valid x.2.1.core := by
  rcases s with ⟨s,b⟩
  cases q with
  | read =>
    simp only [ReceiverIdeal.classical,PMF.support_pure,Set.mem_singleton_iff] at hx
    cases hx; exact hs
  | inject i m =>
    by_cases h : i = 1
    · simp only [ReceiverIdeal.classical,h,ite_true] at hx
      obtain ⟨⟨_,_,_⟩,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact process_valid encS T s.core b m hs _ hy
    · simp only [ReceiverIdeal.classical,h,ite_false,PMF.support_pure,Set.mem_singleton_iff] at hx
      cases hx; exact hs
  | deliver i =>
    by_cases h : i = 0
    · cases hh : s.inbox with
      | none =>
        simp only [ReceiverIdeal.classical,h,ite_true,hh,PMF.support_pure,Set.mem_singleton_iff] at hx
        cases hx; exact hs
      | some m =>
        simp only [ReceiverIdeal.classical,h,ite_true,hh] at hx
        obtain ⟨⟨_,_,_⟩,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        exact process_valid encS T s.core b m hs _ hy
    · simp only [ReceiverIdeal.classical,h,ite_false,PMF.support_pure,Set.mem_singleton_iff] at hx
      cases hx; exact hs

theorem preserves (encS : ProbComp P.EncCoins) (T : Tables P) (q)
    (s : QState (ReceiverIdeal.Data P) V Ref) (hs : ReceiverCore.valid s.1.1.core) (x)
    (hx : x ∈ (act encS T q s).support) : ReceiverCore.valid x.2.1.1.core := by
  rcases s with ⟨s,d⟩
  rcases q with op | ⟨p | p | q,e⟩
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact hs
  · cases p
    simp only [act, PMF.support_pure,Set.mem_singleton_iff] at hx
    cases hx; exact hs
  · simp only [act, PMF.support_pure,Set.mem_singleton_iff] at hx
    cases hx; exact hs
  · cases q <;> (obtain ⟨⟨v,u⟩,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx)
    all_goals first | exact hs | exact schedule_valid encS T s _ hs (v,u) hu

end EchoOT.BatchOT.Global.ReceiverReduced
