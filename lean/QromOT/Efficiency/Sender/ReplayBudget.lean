import QromOT.Efficiency.Sender.Target

/-! Wire the authenticated replay budget to the target challenge controller. -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq Compact AuthenticatedLayout
open AuthReceiverReplayCaller (Command LocalL LocalR LegacyL LegacyR ScopedCaller environment)
open AuthReceiverReplay (Ports Scratch Cache)
open OracleComp (IsCostBounded IsCostBoundedPot)
open Programmable (Public PublicLend)
open GlobalLayout (layout)

variable {P : Params} {Sid W α : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

private def costCall {ι V : Type} {L : ι → Type} (c : ι → ℕ) :
    QOp V ⊕ (Σ q, L q ↪ V) → ℕ
  | .inl _ => 0
  | .inr ⟨q,_⟩ => c q

private theorem splitCost {ι V : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (LE := L) (WZ := V) c = Sum.elim (fun _ => 0) (costCall c) := by
  funext q
  rcases q with _ | _ | ⟨_,_⟩ <;> rfl

/-- Count one local activation and one read per public query or submitted entry. -/
def inputCalls : Command P ⊕ (Caller (Position Sid 2) ×
    Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ
  | .inl _ => 1
  | .inr x => AuthReceiverReplay.inputCost (.inr x : Command P ⊕ _)

/-- Additional budget on the absorbed environment's local activations. -/
def localCalls : Command P ⊕ (Caller (Position Sid 2) ×
    Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ
  | .inl _ => 1
  | .inr _ => 0

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem readBatch_all {V : Type} (k : ℕ) (e : Scratch P Sid ↪ V) (s : Sid)
    (w : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (Value (P := P))) :
    IsCostBounded (portCost (fun _ => 1))
      (AuthReceiverReplay.readBatch (L := LocalL P k) (R := LocalR P) e s w) w.length := by
  induction w with
  | nil => exact .pure _ 0
  | cons entry rest ih =>
    obtain ⟨x,v⟩ := entry
    rw [List.length_cons, Nat.add_comm]
    unfold AuthReceiverReplay.readBatch
    have hr : IsCostBounded (portCost (fun _ => 1))
        (ReceiverBasisRead.readPublic (OtherL := LocalL P k) (OtherSpec := LocalR P) e
          (encodeAddress s x)) 1 := by
      unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
      refine IsCostBounded.bind (n := 0) (m := 1) (.query _) fun _ => ?_
      refine IsCostBounded.bind (n := 1) (m := 0) (.query _) fun _ => ?_
      refine IsCostBounded.bind (n := 0) (m := 0) (.query _) fun _ => ?_
      exact IsCostBounded.bind (n := 0) (m := 0) (.query _) fun _ => .pure _ _
    exact hr.bind (fun _ => ih.bind (m := 0) (fun _ => .pure _ 0))

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem replay_handle_cost (s : Sid) (k : ℕ) (q) (d : Cache P Sid) :
    IsCostBounded (portCost (fun _ => 1))
      (((AuthReceiverReplay.machine (L := LocalL P k) (R := LocalR P) s).handle q).run d)
      (inputCalls q) := by
  rcases q with q | ⟨c, _ | w⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  · exact (IsCostBounded.query _).bind (m := 0) fun _ =>
      (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
  · rcases c with _ | _ | ⟨t, _ | i⟩
    · exact .pure _ _
    · exact .pure _ _
    · by_cases h : t = s
      · simp only [AuthReceiverReplay.machine, StateT.run, h, ite_true]
        exact .pure _ _
      · simp only [AuthReceiverReplay.machine, StateT.run, h, ite_false]
        exact (readBatch_all k _ t w).bind (m := 0) fun _ => .pure _ 0
    · exact .pure _ _

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem narrow_all {V : Type} (k : ℕ)
    (Y : ProbOracleComp (Ports P Sid V (LocalL P k) (LocalR P)) α) {N : ℕ}
    (hY : IsCostBounded (portCost (fun _ => 1)) Y N) :
    IsCostBounded (portCost (fun _ => 1)) (AuthReceiverReplayCaller.narrow k Y) N := by
  unfold AuthReceiverReplayCaller.narrow
  rw [splitCost] at hY ⊢
  apply ProbOracleComp.isCostBounded_simulate _ hY
  rintro (op | ⟨(p | q | r) | ⟨⟩,e⟩)
  · exact .query _
  · exact .query _
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  · exact .query _

variable {AQ AR : Type} {LA : ℕ → AQ → Type}
omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem environment_all (s : Sid) (A : AuthenticatedReceiver.RealAdv P s AQ AR LA)
    (Z : ScopedCaller P s {0} AQ AR LA) (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQT : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    IsCostBounded (portCost (fun _ => 1)) (environment s {0} A Z k z) (Q + Qw + N) := by
  have h : IsCostBounded (portCost inputCalls) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw + N) := by
    refine (hQT.add hN).of_le ?_
    rintro (_ | _ | ⟨_ | ⟨_,_ | _⟩,_⟩) <;> simp [portCost, inputCalls, localCalls, AuthReceiverReplay.inputCost]
  unfold environment AuthReceiverReplayCaller.compile
  apply narrow_all
  have hh := QMachine.isCostBounded_host_link_of_pot
    (AuthReceiverReplay.machine (L := LocalL P k) (R := LocalR P) s) _
    (c := inputCalls) (cI := fun _ => 1) (fun _ => 0) 0 (fun _ => le_rfl)
    (fun q d => by
      simpa only [Nat.add_zero, Nat.zero_add] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (Φ := fun _ => 0)
          (replay_handle_cost s k q d) (fun _ => le_rfl))) h
  simpa only [Nat.add_zero] using hh

/-- The exact parsed caller passed to the challenge controller by the dense test. -/
abbrev cutCaller (s : Sid) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) :=
  ProbOracleComp.simulate FS.senderCall (OTSampleCaller.caller s Y)

open SessionRouting (Word)
open FourPort (Layout)

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem wide_all {a b : ℕ} (L : Layout P Sid a b) (s : Sid) (f : Word a → Word b)
    (e : Fin (a+b) ↪ W) :
    IsCostBounded (portCost (fun _ => 1)) (ReceiverWide.wideQuery L s f e) 4 := by
  unfold ReceiverWide.wideQuery
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  rw [splitCost]
  apply ProbOracleComp.isCostBounded_simulate (cost := costCall (fun _ => 1))
  · rintro (op | ⟨q,e⟩)
    · exact .query _
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · have hc : Sum.elim (fun _ => 0) (costCall (fun _ : FS.Query P => 1)) =
        NativeSequence.hashCost (W := PhysicalRouting.Wires P a b) := by
      funext q
      rcases q with _ | _ | ⟨_,_⟩ <;> rfl
    rw [hc]
    exact RoutingCosts.target_queries _

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem public_compile_all (s : Sid) (bank : Sid → FixedTables.Tables P)
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) {N : ℕ}
    (h : IsCostBounded (portCost (fun _ => 1)) Y N) :
    IsCostBounded (portCost (fun _ => 1)) (ReceiverPublicCaller.caller s bank Y) (4 * N) := by
  have h₁ : IsCostBounded (portCost (fun _ => 1)) (ReceiverPublicCaller.relabel Y) N := by
    unfold ReceiverPublicCaller.relabel
    rw [splitCost] at h ⊢
    apply ProbOracleComp.isCostBounded_simulate _ h
    rintro (op | ⟨(p | q) | ⟨⟩,e⟩) <;> exact .query _
  have h₄ := h₁.mul_of_le (c := 4) (cost' := portCost (fun _ => 4)) (by
    rintro (_ | _ | ⟨_,_⟩) <;> simp [portCost])
  rw [Nat.mul_comm] at h₄
  unfold ReceiverPublicCaller.caller ReceiverWide.compile
  rw [splitCost] at h₄ ⊢
  apply ProbOracleComp.isCostBounded_simulate _ h₄
  intro q
  rw [← splitCost]
  rcases q with op | ⟨(p | r) | ⟨⟩,e⟩
  · exact .query _
  · refine IsCostBounded.mono (n := 1) ?_ (show 1 ≤ 4 by decide)
    exact .query _
  · cases r <;> unfold ReceiverWide.translate ReceiverWide.classical <;>
      refine IsCostBounded.mono (n := 1 + 0) ?_ (show 1 + 0 ≤ 4 by decide) <;>
      exact IsCostBounded.bind (n := 1) (m := 0) (.query _) fun _ => .pure _ 0
  · exact wide_all _ _ _ _

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem senderCall_all
    (Y : ProbOracleComp (ReceiverWide.Target P W) α) {N : ℕ}
    (h : IsCostBounded (portCost (fun _ => 1)) Y N) :
    IsCostBounded (portCost (fun _ => 1)) (ProbOracleComp.simulate FS.senderCall Y) N := by
  rw [splitCost] at h ⊢
  apply ProbOracleComp.isCostBounded_simulate _ h
  rintro (op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | q),e⟩)
  · exact .query _
  · by_cases hi : i = 0 <;> simp only [FS.senderCall,hi,ite_true,ite_false]
    · exact .pure _ _
    · exact .query _
  · by_cases hi : i = 0 <;> simp only [FS.senderCall,hi,ite_true,ite_false]
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

omit [Nonempty P.OutSeed] in
theorem cutCaller_all (s : Sid) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    [Wires W] {N : ℕ} (h : IsCostBounded (portCost (fun _ => 1)) Y N) :
    IsCostBounded (portCost (fun _ => 1)) (cutCaller s Y) (4 * N) := by
  have hwide : IsCostBounded (portCost (fun _ => 1)) (OTSampleCaller.caller s Y) (4 * N) := by
    unfold OTSampleCaller.caller
    rw [splitCost, ← Nat.zero_add (4 * N)]
    apply IsCostBounded.bind (n := 0) (m := 4 * N)
    · exact ProbOracleComp.isCostBounded_sample _ _
    · intro bank
      rw [← splitCost]
      exact public_compile_all s bank Y h
  exact senderCall_all _ hwide

/-- All four target-table ports together, under every supplied vector challenge.
The query budget includes network activations and reads triggered by foreign writes. -/
theorem actual_target_reads (s : Sid) (keyS : ProbComp P.KeyCoins) (ch : CorruptSender.Lattice.Challenge P)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQT : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q + Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    let Y := cutCaller s (environment s {0} A Z k z)
    IsCostBounded (portCost (fun _ => 1)) (((FS.KeyMemory.sampleMachine keyS ch).host _).link Y)
      (activation P * (4 * (Q + Qw + N))) :=
  target_reads keyS ch _ (cutCaller_all s _ (environment_all s A Z k z hQT hN))

end QromOT.BatchOT.Global.CertifiedSender
