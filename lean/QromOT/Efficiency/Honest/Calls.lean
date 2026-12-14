import QromOT.Efficiency.Honest.Install
import QromOT.Efficiency.Simulator.Link.Honest

/-! # Uniform public read allowance of the real protocol's source branches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTCalls

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact ReceiverHonestProgram
open CertifiedSimHonest (value_bound)
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params}

abbrev rows (P : Params) := Fintype.card P.Row
abbrev checks (P : Params) := Fintype.card P.Check

def cap (P : Params) : ℕ := 6 + 5 * rows P + 2 * checks P + 2 * P.n

theorem firstFlight (dflt : P.Table) (r : RecvCoins P) :
    IsQueryBounded (OTReal.firstFlight dflt r) (3 * rows P + 1) := by
  have h₂ (t : P.Table) : (flight1Reads₂ r t).card ≤ rows P := by
    unfold flight1Reads₂
    exact Finset.card_image_le.trans (by simp)
  have h₁ : (flight1Reads r).card ≤ 2 * rows P := by
    unfold flight1Reads
    refine (Finset.card_union_le _ _).trans ?_
    have h : (Finset.univ : Finset P.Row).card = rows P := by simp
    rw [two_mul, ← h]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  unfold OTReal.firstFlight
  refine ((value_bound dflt _ _ _ _ h₂).mono (show _ ≤ 3 * rows P by omega)).bind
    (m := 1) fun _ => ?_
  exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

theorem checked [Nonempty P.Seed] (dflt : P.Table) (r : RecvCoins P) (d : BitVec P.wb)
    (reply : P.Flight4) :
    IsQueryBounded (OTReal.checked dflt r d reply) (5 + checks P) := by
  have h₁ (c : RecvCoins P) : (flight4Reads c).card ≤ 3 := by
    unfold flight4Reads
    exact (Finset.card_insert_le _ _).trans (by
      have h : ({⟨.tweakExp,c.ρ⟩,⟨.checkExp,c.ρ⟩} : Finset P.Addr).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega)
  have h₂ (c : RecvCoins P) (t : P.Table) : (flight4Reads₂ c reply t).card ≤ checks P := by
    unfold flight4Reads₂
    exact Finset.card_image_le.trans (by simp)
  unfold OTReal.checked
  refine IsCostBounded.mono (n := 1 + (1 + (3 + checks P))) ?_ (by omega)
  have hb : IsQueryBounded (binding reply.1) 1 := by
    unfold binding
    exact (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ _)
  refine hb.bind (fun h => IsCostBounded.bind (n := 1) (m := 3 + checks P) ?_ ?_)
  · exact .query _
  · intro y
    exact (value_bound _ _ _ _ _ (h₂ _)).mono (by have := h₁ { r with ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›) }; omega)

theorem response [Nonempty P.Seed] (dflt : P.Table) (s : SendCoins P) (K : P.Flight1) :
    IsQueryBounded (ReceiverRealReads.response dflt s K) (6 + 5 * rows P + 2 * checks P) := by
  let R := 5 * rows P + 1
  let C := 2 + 2 * checks P
  have h₀ := value_bound dflt (packetReads K) (packetReads₂ K)
    (fun T => Sender.packet T s K) _ (packetReads₂_card_le K)
  have hp := packetReads_card_le K
  have hb (p : P.Packet) : IsQueryBounded (binding p) 1 := by
    unfold binding
    exact (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ _)
  have hf : IsQueryBounded (first K) 1 := by
    unfold first
    exact (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ _)
  have ht (ρ : P.Seed) : (tagReads (P := P) ρ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have ht₂ (ρ : P.Seed) (T : P.Table) : (tagReads₂ s ρ T).card ≤ 2 * checks P := by
    unfold tagReads₂
    exact Finset.card_image_le.trans (by simp [Nat.mul_comm])
  unfold ReceiverRealReads.response
  refine IsCostBounded.mono (n := R + (1 + (1 + (1 + C)))) ?_ (by dsimp [R,C]; omega)
  refine (h₀.mono (show _ ≤ R by dsimp [R,rows]; omega)).bind (fun p =>
    (hb p).bind (fun h => hf.bind (fun d => IsCostBounded.bind (n := 1) (m := C) ?_ ?_)))
  · exact .query _
  · intro y
    let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
    exact (((value_bound dflt (tagReads ρ) (tagReads₂ s ρ) _ _ (ht₂ ρ)).mono
      (show _ ≤ C by have := ht ρ; dsimp [C]; omega)).bind (m := 0) (fun _ => .pure _ _)).mono (by omega)

theorem senderPayload (dflt : P.Table) (s : SendCoins P) (m : P.Pairs)
    (r : P.Flight4 × P.L) (u : P.Flight5) :
    IsQueryBounded (ReceiverRealReads.payload dflt s m r u) (2 * P.n) := by
  have h : (flight6Reads s r u).card ≤ 2 * P.n := by
    unfold flight6Reads
    exact Finset.card_image_le.trans (by simp [Nat.mul_comm])
  exact (value_bound dflt _ (fun _ => ∅) _ 0 (by simp)).mono (by simpa using h)

theorem receiverPayload (dflt : P.Table) (r : RecvCoins P) (σ : P.Choice)
    (lab : P.Row → P.L) (y : P.Flight6) : IsQueryBounded (OTReal.decodePayload dflt r σ lab y) P.n := by
  have h : (outputReads r σ lab y).card ≤ P.n := by
    unfold outputReads
    exact Finset.card_image_le.trans (by simp)
  exact (value_bound dflt _ (fun _ => ∅) _ 0 (by simp)).mono (by simpa using h)


private theorem response_le_cap : 6 + 5 * rows P + 2 * checks P ≤ cap P := by unfold cap; omega
private theorem first_le_cap : 3 * rows P + 1 ≤ cap P := by unfold cap; omega
private theorem check_le_cap : 5 + checks P ≤ cap P := by unfold cap; omega
private theorem senderPayload_le_cap : 2 * P.n ≤ cap P := by unfold cap; omega
private theorem recvPayload_le_cap : P.n ≤ cap P := by unfold cap; omega

variable [Nonempty P.Seed]

theorem sendStep (dflt : P.Table) (s : ReceiverRealReads.Memory P) :
    IsQueryBounded (ReceiverRealReads.senderStep dflt s) (cap P) := by
  unfold ReceiverRealReads.senderStep
  split
  · exact ((response dflt s.coins _).bind (m := 0) (fun _ => .pure _ _)).mono
      (by simpa using response_le_cap (P := P))
  · split
    · exact ((senderPayload dflt s.coins _ _ _).bind (m := 0) (fun _ => .pure _ _)).mono
        (by simpa using senderPayload_le_cap (P := P))
    · exact .pure _ _
  · exact .pure _ _

theorem recvStep (dflt : P.Table) (start : Bool) (st : OTReal.Local P) :
    IsQueryBounded (OTReal.recv dflt start st) (cap P) := by
  unfold OTReal.recv
  split
  · split
    · exact ((firstFlight dflt st.r).bind (m := 0) (fun _ => .pure _ _)).mono
        (by simpa using first_le_cap (P := P))
    · exact .pure _ _
  · split
    · exact .pure _ _
    · refine ((checked dflt st.r _ _).bind (m := 0) (fun r => ?_)).mono
        (by simpa using check_le_cap (P := P))
      cases r <;> exact .pure _ _
  · split
    · exact .pure _ _
    · refine ((receiverPayload dflt st.r _ _ _).bind (m := 0) (fun r => ?_)).mono
        (by simpa using recvPayload_le_cap (P := P))
      cases r <;> exact .pure _ _
  · exact .pure _ _

theorem network (C : Finset (Fin 2)) (dflt : P.Table) (q : ReceiverRuntime.Schedule P) (s : OTReal.Local P) :
    IsQueryBounded (OTReal.network C dflt q s) (cap P) := by
  have hs (s' : OTReal.Local P) : IsQueryBounded (OTReal.send dflt s') (cap P) := by
    unfold OTReal.send
    exact ((sendStep dflt s'.sender).bind (m := 0) (fun _ => .pure _ _)).mono (by omega)
  cases q with
  | deliver i =>
    simp only [OTReal.network]
    split
    · exact .pure _ _
    · split
      · exact hs _
      · exact recvStep _ _ _
  | read i => exact .pure _ _
  | inject i msg =>
    simp only [OTReal.network]
    split
    · exact .pure _ _
    · split <;> split
      · exact .pure _ _
      · exact recvStep _ _ _
      · exact .pure _ _
      · exact hs _

theorem schedule (dflt : P.Table) (q : ReceiverRuntime.Schedule P) (s : ReceiverRealReads.Memory P) :
    IsQueryBounded (ReceiverReal.schedule dflt q s) (cap P) := by
  cases q with
  | deliver i =>
    simp only [ReceiverReal.schedule]
    split
    · exact sendStep _ _
    · exact .pure _ _
  | read i => exact .pure _ _
  | inject i msg =>
    simp only [ReceiverReal.schedule]
    split
    · exact sendStep _ _
    · exact .pure _ _



section Native
open ReceiverRuntime
variable {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Every real activation has a source program with the same public read cap.
The cap includes all private reads across adaptive continuations. -/
theorem activation_source_bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (OTReal.protocol sid encS keyS k C).State) :
    ∃ code : ReceiverHonestProgram.Code P
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) q ×
        (OTReal.protocol sid encS keyS k C).State),
      ((OTReal.protocol sid encS keyS k C).handle q).run s =
        ProbOracleComp.simulate (ReceiverReal.interpret sid) code ∧
      IsQueryBounded code (cap P) := by
  revert s
  let motive (M : QMachine (ReceiverReal.Reg P Sid) (ReceiverReal.SetupL P Sid k)
      Programmable.PublicSpec (Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)))) :=
    ∀ s : M.State, ∃ code : ReceiverHonestProgram.Code P (_ × M.State),
      (M.handle q).run s = ProbOracleComp.simulate (ReceiverReal.interpret sid) code ∧
      IsQueryBounded code (cap P)
  change motive (OTReal.protocol sid encS keyS k C)
  by_cases h : C = {1}
  · subst C
    rw [OTReal.receiver_machine]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact ⟨pure _,rfl,.pure _ _⟩
    · refine ⟨ReceiverReal.schedule (Classical.choice ‹Nonempty P.Table›) q s,?_,schedule _ _ _⟩
      simp [ReceiverReal.protocol, StateT.run]
  · unfold OTReal.protocol
    rw [ite_eq_right h]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact ⟨pure _,rfl,.pure _ _⟩
    · exact ⟨OTReal.network C (Classical.choice ‹Nonempty P.Table›) q s,rfl,network _ _ _ _⟩

end Native



open HonestQPTInstall CertifiedSimLower BasisGates

private theorem load_setup_zero {ι V : Type} {L I : ι → Type} {n : ℕ}
    (e : Fin n ↪ V) (v : Fin n → Bool) :
    IsCostBounded (portCost (fun _ => 1)) (load (L := L) (I := I) e v) 0 := by
  unfold load
  generalize (List.finRange n).filter v = l
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    rw [emit]
    have hq (q : _) : IsCostBounded (portCost (fun _ => 1))
        (ProbOracleComp.query (spec := QPorts V L I) q) (portCost (fun _ => 1) (.inr q)) :=
      IsCostBounded.query _
    exact (hq (.inl _)).bind (n := 0) (m := 0) (fun _ => ih)

omit [Nonempty P.Seed] in
private theorem interpreted_bound {Sid Lend : Type} [Session Sid] (sid : Sid) (i : Fin 2)
    (q : ReceiverPhysicalTrigger.Action P) :
    IsCostBounded (portCost (fun _ => 1)) (ProbOracleComp.simulate (replace load)
      (installedInterpret (Lend := Lend) sid i q)) 1 := by
  rcases q with ⟨g,x⟩ | q
  · unfold installedInterpret HonestQPTAtomic.read
    rw [ProbOracleComp.simulate_map]
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    simp only [ReceiverBasisRead.readWord, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, replace_xor]
    refine (load_setup_zero _ _).bind (n := 0) (m := 1) fun _ => ?_
    refine IsCostBounded.bind (n := 1) (m := 0) ?_ (fun _ => ?_)
    · exact .query _
    · refine IsCostBounded.bind (n := 0) (m := 0) ?_ (fun y => ?_)
      · exact .query _
      · exact (load_setup_zero _ y).bind (n := 0) (m := 0) (fun _ => .pure _ _)
  · exact .pure _ _

/-- Query complexity of the actual installed, elementary real protocol.
Classical work and the elementary device operations are charged separately. -/
theorem native_setup_bound {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (CertifiedReal.protocol sid encS keyS k C).State) :
    IsCostBounded (portCost (fun _ => 1))
      ((((Quantum.GlobalPort.bindTarget (CertifiedReal.protocol sid encS keyS)) k C).handle q).run s) (cap P) := by
  obtain ⟨code,hCode,hBudget⟩ := activation_source_bound sid encS keyS k C q s
  rw [activation_of_source sid encS keyS k C q s code hCode,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hBudget.interpret (fun x => ?_)
  rcases x with n | q'
  · exact (show IsCostBounded (portCost (fun _ => 1)) (OracleComp.query (.inl n)) 0 from
      IsCostBounded.query _).mono (by omega)
  · exact interpreted_bound sid (activeParty q) q'



omit [Nonempty P.Seed] in
private theorem interpreted_total_bound {Sid Lend : Type} [Session Sid] (sid : Sid) (i : Fin 2)
    (q : ReceiverPhysicalTrigger.Action P) :
    IsQueryBounded (ProbOracleComp.simulate (replace load) (installedInterpret (Lend := Lend) sid i q))
      (2 * Fintype.card (ReceiverReal.Reg P Sid) + 2) := by
  let w := GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P
  have hEq : Fintype.card (ReceiverReal.Reg P Sid) = w := by simp [ReceiverReal.Reg,w]
  rw [hEq]
  rcases q with ⟨g,x⟩ | q
  · unfold installedInterpret HonestQPTAtomic.read
    rw [ProbOracleComp.simulate_map]
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    simp only [ReceiverBasisRead.readWord, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, replace_xor]
    refine IsCostBounded.mono (n := w + (1 + (1 + w))) ?_ (by omega)
    refine (load_count _ _).bind (n := w) (m := 1 + (1 + w)) fun _ => ?_
    refine IsCostBounded.bind (n := 1) (m := 1 + w) ?_ (fun _ => ?_)
    · exact .query _
    · refine IsCostBounded.bind (n := 1) (m := w) ?_ (fun y => ?_)
      · exact .query _
      · exact (load_count _ y).bind (n := w) (m := 0) (fun _ => .pure _ _)
  · exact .pure _ _

/-- Resource bound for every elementary activation, including both basis
loads and the measurement. The separate setup-only count remains sharper. -/
theorem native_total_bound {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (CertifiedReal.protocol sid encS keyS k C).State) :
    IsQueryBounded
      ((((Quantum.GlobalPort.bindTarget (CertifiedReal.protocol sid encS keyS)) k C).handle q).run s)
      (cap P * (2 * Fintype.card (ReceiverReal.Reg P Sid) + 2)) := by
  obtain ⟨code,hCode,hBudget⟩ := activation_source_bound sid encS keyS k C q s
  rw [activation_of_source sid encS keyS k C q s code hCode]
  exact CertifiedSimReceiver.simulate_bound (interpreted_total_bound sid (activeParty q)) hBudget (by omega)


end QromOT.BatchOT.Global.HonestQPTCalls
