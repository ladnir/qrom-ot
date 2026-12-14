import QromOT.Efficiency.Sampling.Elementary

/-! # Per-request cache growth, including every supported device reply -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows
open AuthenticatedLayout AuthReceiverReplay CertifiedHash
open AuthReceiverReplayCaller (writeCost)
open AuthenticatedAbsorb (direct)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem senderWith_growth (sid : Sid) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (tables : KeyMemory.Coins P → Sid → FixedTables.Tables P)
    (D : SenderPlan P Sid) (b : ℕ) (q) (s : DirectState P Sid)
    (r) (h : r ∈ OracleComp.support (((senderWith sid keyS κ tables D b).handle q).run s)) :
    (r.2 : DirectState P Sid).2.length ≤ s.2.length + direct (writeCost (P := P)) q := by
  obtain ⟨⟨d,m⟩,c⟩ := s
  rcases q with (⟨i,y⟩ | _ | req) | ⟨origin,_ | ws⟩
  all_goals simp [senderWith,StateT.run] at h
  all_goals try subst r; exact le_rfl
  · rcases h with ⟨_,_,rfl⟩
    exact le_rfl
  · subst r
    exact directProgram_length sid _ origin ws c

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem honestClean_growth (H : RowHiding P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (b : ℕ)
    (q) (s : HonestDirectState H Sid)
    (r) (h : r ∈ OracleComp.support (((honestClean H sid encS keyS base foreign ch κ D b).handle q).run s)) :
    (r.2 : HonestDirectState H Sid).2.2.length ≤ s.2.2.length + direct (writeCost (P := P)) q := by
  obtain ⟨st,front,c⟩ := s
  rcases q with (⟨i,y⟩ | _ | req) | ⟨origin,_ | ws⟩
  all_goals simp only [honestClean,StateT.run] at h
  · simp at h
    subst r
    exact le_rfl
  · simp at h
    subst r
    exact le_rfl
  · rw [OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨⟨v,u⟩,_,h⟩ := h
    rw [OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨⟨⟨m,v'⟩,u'⟩,_,h⟩ := h
    simp at h
    subst r
    exact le_rfl
  · rw [OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨⟨v,u⟩,_,h⟩ := h
    rw [OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨_,_,h⟩ := h
    simp at h
    subst r
    exact le_rfl
  rcases origin with _ | _ | ⟨j,_ | _⟩
  all_goals try simp at h; subst r; exact Nat.le_add_right _ _
  by_cases hj : j = sid <;> cases ws <;> simp only [hj,ite_true,ite_false] at h
  all_goals try simp at h; subst r; exact Nat.le_add_right _ _
  rw [OracleComp.mem_supportWith_bind_iff] at h
  obtain ⟨⟨v,u⟩,_,h⟩ := h
  simp at h
  subst r
  simp only [List.length_append,deltaBatch,List.length_map]
  exact le_of_eq (Nat.add_comm ..)

end QromOT.BatchOT.Global.CertifiedFixed
