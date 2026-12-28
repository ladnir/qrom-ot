module

public import QromOT.Security.OracleSimulation.SimSenderCore
public import QromOT.Security.OracleSimulation.PassiveBudget

/-! # Native machine operation bound for the corrupt-sender simulator -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
  QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep callF)
open ReceiverCore (Ports ideal)

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]

open OracleComp (IsQueryBounded IsCostBounded)

variable {V : Type}

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
private theorem oracle_budget {α : Type} (s : Memory P) {p : ProbOracleComp (ROPorts P V) α}
    {c : ℕ} (h : IsQueryBounded p c) :
    IsQueryBounded (ProbOracleComp.simulate (oracle s) p) c := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples _ h
  rintro (op | ⟨q,w⟩)
  · exact IsCostBounded.query _
  · cases q with
    | mainQuery | bindQuery | bindRead => exact IsCostBounded.query _
    | mainRead a =>
      simp only [oracle]
      split
      · exact .pure _ _
      · exact IsCostBounded.query _

omit [Nonempty P.OutSeed] in
theorem first_budget (s : Memory P) :
    IsQueryBounded (first (V := V) s) (Fintype.card P.Row) := by
  have h : (firstSetup (P := P)).card ≤ Fintype.card P.Row := Finset.card_image_le.trans (by simp)
  have hk := readEval_isBounded (V := V) dfltTable (firstSetup (P := P)) (fun _ => ∅)
    (fun T => honestKeys T s.k) 0 (fun _ => by simp)
  exact ((oracle_budget s hk).bind (m := 0) fun _ => .pure _ _).mono (by omega)

abbrev tagCount (P : Params) := (Fintype.card P.Row + 1) * Fintype.card P.Check
abbrev handlerBudget (P : Params) := Fintype.card P.Row + tagCount P + 2 * P.n + 9

theorem decide_budget (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4) :
    IsQueryBounded (decideS (V := V) cfg s h f) (tagCount P + 7) := by
  have draw {α : Type} [Fintype α] [Nonempty α] (x : Option α) :=
    isQueryBounded_sample (spec := Ports P V) (drawOpt_isQueryBounded x)
  refine ((draw s.b).bind (m := tagCount P + 6) fun b => ?_).mono (by omega)
  refine ((draw s.ab).bind (m := tagCount P + 5) fun ab => ?_).mono (by omega)
  have hb : IsQueryBounded (readBind (V := V) f.1) 1 := IsCostBounded.query _
  refine ((oracle_budget s hb).bind (m := tagCount P + 4) fun _ => ?_).mono (by omega)
  have hd := readDecision_isBounded (W := V) dfltTable cfg s.ρ (fun i a => s.k (i,a)) f b ab
  refine ((oracle_budget s hd).bind (m := 1) fun d => ?_).mono (by unfold tagCount; omega)
  dsimp only
  split
  · exact ((isQueryBounded_sample (uniform_isQueryBounded _)).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact .pure _ _

theorem decision_budget (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4) :
    IsQueryBounded (decision (V := V) cfg s h f) (tagCount P + 9) := by
  refine ((IsCostBounded.query _).bind (m := tagCount P + 8) fun st => ?_).mono (by omega)
  split
  · refine ((decide_budget cfg s h f).bind (m := 1) fun r => ?_).mono (by omega)
    split
    · exact .pure _ _
    · exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact .pure _ _

omit [Nonempty P.OutSeed] in
theorem six_budget (s : Memory P) (h : P.Flight2) (f : P.Flight4) (f6 : P.Flight6) :
    IsQueryBounded (six (V := V) s h f f6) (2 * P.n + 2) := by
  unfold six
  split
  · rename_i fin _
    have hreads := readEval_isBounded (V := V) dfltTable (Finset.univ.image (outAddress f6.1 fin))
      (fun _ => ∅) (fun T => simPairs (T.out f6.1) fin.D fin.ystar fin.u f6.2) 0 (fun _ => by simp)
    have hcard : (Finset.univ.image (outAddress f6.1 fin)).card ≤ 2 * P.n :=
      Finset.card_image_le.trans (by simp [Nat.mul_comm])
    refine ((oracle_budget s hreads).bind (m := 2) fun _ => ?_).mono (by omega)
    exact (IsCostBounded.query _).bind (m := 1) fun _ =>
      ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
  · exact .pure _ _

theorem recv_budget (cfg : SimConfig P) (s : Memory P) (m : Flight P) :
    IsQueryBounded (recv (V := V) cfg s m) (handlerBudget P) := by
  unfold recv
  split
  · exact .pure _ _
  · exact (decision_budget _ _ _ _).mono (by unfold handlerBudget; omega)
  · exact (six_budget _ _ _ _).mono (by unfold handlerBudget; omega)
  · exact .pure _ _

theorem net_budget (cfg : SimConfig P) (q : NetQ P) (s : Memory P) :
    IsQueryBounded (net cfg q s) (handlerBudget P) := by
  cases q with
  | read i => exact .pure _ _
  | deliver i =>
    simp only [net]
    split
    · split
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((first_budget _).mono (by unfold handlerBudget; omega))
      · split
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_budget _ _ _)
        · exact .pure _ _
    · exact .pure _ _
  | inject i m =>
    simp only [net]
    split
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_budget _ _ _)
    · exact .pure _ _
  | ro q =>
    cases q with
    | mainQuery =>
      exact ((IsCostBounded.query _).bind (m := 1) fun _ => ((IsCostBounded.query _).bind (m := 0)
        fun _ => .pure _ _).mono (by omega)).mono (by unfold handlerBudget; omega)
    | bindQuery =>
      exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by unfold handlerBudget; omega)

variable [Nonempty P.Seed]

theorem controller_budget {keyS : ProbComp P.KeyCoins} (cfg : SimConfig P) {c : ℕ}
    (hk : IsQueryBounded keyS c) : (controller keyS cfg).IsBounded
      (Fintype.card (P.Row × ZMod 2) * c + handlerBudget P) := by
  refine ⟨((uniform_isQueryBounded _).bind fun _ => (samplePi_isQueryBounded hk).bind fun _ =>
    (uniform_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by unfold handlerBudget; omega), ?_⟩
  rintro (q | q) s
  · exact .pure _ _
  · exact (net_budget cfg q s).mono (by omega)

/-- Native sampler and per-activation call bound after installing the two compressed registers. -/
theorem simSc_isBounded {keyS : ProbComp P.KeyCoins} (cfg : SimConfig P) {c : ℕ}
    (hk : IsQueryBounded keyS c) : (simSc keyS cfg).IsBounded
      ((Fintype.card (P.Row × ZMod 2) * c + handlerBudget P) * 4 + 3) := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  exact (controller_budget cfg hk).comp (keepRight_bound _ (FLend P) (FSpec P) hp)

end QromOT.BatchOTq.Compact.SimSender
