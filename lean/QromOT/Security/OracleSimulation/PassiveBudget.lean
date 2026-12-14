module

public import QromOT.Security.OracleSimulation.PassiveController
public import QromOT.Security.OracleSimulation.ParallelBudget

/-! # Operation bounds of the passive compressed simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec)
open OracleComp (IsQueryBounded IsCostBounded)

/-- The typed compressed oracle performs one gate for a query and three device operations
for a classical read, including resetting its scratch register. -/
theorem compressedRO_bound {X : Type} [Fintype X] [DecidableEq X] (V : X → Type)
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] [∀ x, DecidableEq (V x)] {a w : ℕ}
    (addr : (Fin a → Bool) → Option X) (enc : (x : X) → V x ↪ (Fin w → Bool)) :
    (CompressedRO V addr enc).IsBounded 3 := by
  refine ⟨.pure _ _, ?_⟩
  intro q s
  cases q with
  | query S => exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by decide)
  | read x =>
    iterate 3
      refine IsCostBounded.liftBind_iff.mpr ⟨by decide, fun _ => ?_⟩
    exact .pure _ _

/-- Installing one closed backend and forwarding another port family costs at most the
backend's bound or one call, whichever is larger. -/
theorem keepRight_bound {O ι ι' : Type} {L S : ι → Type} (B : Parallel.Closed O L S)
    (L' S' : ι' → Type) {t : ℕ} (h : B.IsBounded t) :
    (Parallel.keepRight B L' S').IsBounded (max 1 t) := by
  refine ⟨h.1.mono (Nat.le_max_right _ _), ?_⟩
  rintro (q | q) s
  · exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (Nat.le_max_left _ _)
  · apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _ (h.2 q s)
    rintro (op | ⟨i, _⟩)
    · exact IsCostBounded.query _
    · exact i.elim

variable {P : Params} [Nonempty P.Table]

/-- Each protocol activation of the compressed oracle costs at most seven operations. -/
theorem protocolCompressed_isBounded : (protocolCompressed P).IsBounded 7 := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  exact (protocolOracleAdapter_isBounded P).comp hp

theorem passiveReady_isBounded {V : Type} (H : RowHiding P) (s : PassiveCoins H ⊕ PassiveSt P) :
    IsQueryBounded (passiveReady (V := V) H s)
      (5 * Fintype.card P.Row + Fintype.card P.Check + 3) := by
  cases s with
  | inr s => exact .pure _ _
  | inl c =>
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _ (readPassiveView_isBounded H c.n c.ρ c.ab c.sc c.tl c.W)
    rintro (op | ⟨i, w⟩) <;> exact IsCostBounded.query _

theorem passiveWarm_isBounded (q : PassiveQ P) (s : PassiveSt P) :
    IsQueryBounded (passiveWarm q s) 2 := by
  rcases q with q | q
  · exact .pure _ _
  cases q with
  | read i => exact .pure _ _
  | inject i m => exact .pure _ _
  | ro q => exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by decide)
  | deliver i =>
    refine (IsCostBounded.bind (m := 0) ?_ fun _ => IsCostBounded.pure _ _)
    refine ProbOracleComp.isQueryBounded_simulate_withSamples (handler := passF) ?_
      (simNet_isQueryBounded (.deliver i) (s.attach dfltTable (fun _ => 0)))
    rintro (op | ⟨i, w⟩) <;> exact IsCostBounded.query _

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- A single polynomial bounds the initial sampler and all activations, including the first
call that initializes the transcript. -/
theorem passiveController_isBounded {encS : ProbComp P.EncCoins} (H : RowHiding P) {c : ℕ}
    (hc : IsQueryBounded encS c) : (passiveController encS H).IsBounded
      (Fintype.card P.Row * c + 5 * Fintype.card P.Row + Fintype.card P.Check + 11) := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr ?_, fun q s => ?_⟩
  · have u := uniform_isQueryBounded
    have hs := sendCoinsS_isQueryBounded hc
    exact ((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => hs.bind fun _ =>
      (u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · exact ((passiveReady_isBounded H s).bind fun v =>
      (passiveWarm_isBounded q v).bind (m := 0) fun _ => .pure _ _).mono (by omega)

/-- A call-count bound for the native passive simulator with both compressed registers. -/
theorem simPc_isBounded {encS : ProbComp P.EncCoins} (H : RowHiding P) {c : ℕ}
    (hc : IsQueryBounded encS c) : (simPc encS H).IsBounded
      ((Fintype.card P.Row * c + 5 * Fintype.card P.Row + Fintype.card P.Check + 11) * 8 + 7) :=
  (passiveController_isBounded H hc).comp
    (keepRight_bound (protocolCompressed P) (FLend P) (FSpec P) protocolCompressed_isBounded)

end QromOT.BatchOTq.Compact
