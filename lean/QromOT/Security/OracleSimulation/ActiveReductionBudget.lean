module

public import QromOT.Security.OracleSimulation.ActiveReduction
public import QromOT.Security.OracleSimulation.PassiveBudget

/-! # Native operation bounds for the active reduction -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender Cslib
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params}

theorem refresh_bound (slice : P.Addr → Bool) (wr : (x : P.Addr) → Option (P.Val x)) :
    (refreshProtocol slice wr).IsBounded 3 := by
  refine ⟨.pure _ _, ?_⟩
  intro q s
  cases q with
  | mainQuery => exact (IsCostBounded.query _).bind (m := 2) fun _ =>
      (IsCostBounded.query _).bind (m := 1) fun _ =>
        (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
  | mainRead a =>
    unfold refreshProtocol
    cases hs : slice a <;> cases hw : wr a <;> simp only [hs, hw] <;>
      first | exact .pure _ _ | exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by decide)
  | bindRead | bindQuery => exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by decide)

private theorem triple_cost {ι α : Type} {I : ι → Type} {z : OracleComp I α} {n : ℕ}
    (h : IsQueryBounded z n) : IsCostBounded (fun _ => 3) z (3 * n) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    exact (IsCostBounded.liftBind (cost := fun _ => 3) q cont _ ih).mono (by omega)

theorem routed_bound {V α : Type} (c : Coins P) (s : Warm P) (p : ProbOracleComp (ROPorts P V) α)
    {n : ℕ} (hp : IsQueryBounded p n) : IsQueryBounded (routed c s p) (3 * n) := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples (handler := liftImports (fun _ : KeyQ => Empty) (KeySpec P))
  · rintro (op | ⟨i,v⟩) <;> exact IsCostBounded.query _
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine IsCostBounded.interpret (fun q => ?_) (triple_cost hp)
  rcases q with n | op | ⟨i,e⟩
  · exact (isQueryBounded_sample (IsCostBounded.query (spec := unifSpec) n)).mono (by decide)
  · exact (IsCostBounded.query _).mono (by decide)
  · apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _ ((refresh_bound _ _).2 i ())
    rintro (op | ⟨j,wires⟩) <;> exact IsCostBounded.query _

variable [Nonempty P.Table]

def reads (P : Params) := max (4 + Fintype.card P.Check) P.n

theorem honest_bound {V : Type} (s : QromOT.BatchOTq.RState P) (m : Flight P) :
    IsQueryBounded (receiverOnQ (V := V) s m) (reads P) := by
  obtain ⟨rc, σ, ph, out⟩ := s
  cases ph <;> cases m <;> try exact .pure _ _
  case wait4.f4 h f =>
    cases σ with
    | none => exact .pure _ _
    | some σ =>
      have h₁ : (flight4Reads rc).card ≤ 3 := by
        unfold flight4Reads
        calc _ ≤ _ := Finset.card_insert_le _ _
             _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
             _ = _ := by simp
      have h₂ (t : P.Table) : (flight4Reads₂ rc f t).card ≤ Fintype.card P.Check :=
        Finset.card_image_le.trans (by simp)
      have hh : IsQueryBounded (readBind (V := V) f.1) 1 := IsCostBounded.query _
      apply IsCostBounded.mono _ (Nat.le_max_left _ _)
      refine (hh.bind (m := (flight4Reads rc).card + Fintype.card P.Check) (fun y => ?_)).mono (by omega)
      refine (readEval_isBounded _ _ _ _ _ h₂).bind (m := 0) fun r => ?_
      cases r <;> exact .pure _ _
  case wait6.f6 lab f =>
    cases σ with
    | none => exact .pure _ _
    | some σ =>
      have hh : (outputReads rc σ lab f).card ≤ P.n :=
        Finset.card_image_le.trans (by simp)
      apply IsCostBounded.mono _ (Nat.le_max_right _ _)
      refine ((readEval_isBounded _ _ _ _ 0 (fun _ => by simp)).bind (m := 0) (fun r => ?_)).mono (by omega)
      cases r <;> exact .pure _ _

theorem receive_bound {V : Type} (c : Coins P) (s : Warm P) (m : Flight P) :
    IsQueryBounded (receiveFlight (V := V) c s m) (3 * reads P) :=
  (routed_bound c s _ (honest_bound s.recv m)).bind (m := 0) fun _ => .pure _ _

theorem step_bound (c : Coins P) (s : Warm P) (q : RIdx P) :
    IsQueryBounded (step c s q) (3 * reads P) := by
  have h₁ : 1 ≤ reads P := (show 1 ≤ 4 + Fintype.card P.Check by omega).trans (Nat.le_max_left _ _)
  rcases q with ⟨i,x⟩ | z | z
  · by_cases hi : i = 0 <;> simp only [step, hi, ↓reduceIte]
    · exact .pure _ _
    · cases receiverInput x s.recv
      exact .pure _ _
  · exact .pure _ _
  · cases z with
    | ro o =>
      exact ((routed_bound c s _ (IsCostBounded.query _)).bind (m := 0)
        (fun _ => IsCostBounded.pure _ 0)).mono (by omega)
    | read i => exact .pure _ _
    | inject i m =>
      by_cases hi : i = 0 <;> simp only [step, hi, ↓reduceIte]
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (receive_bound _ _ _)
      · exact .pure _ _
    | deliver i =>
      by_cases hi : i = 1
      · cases hp : s.recv.phase <;> cases hs : s.sout <;> simp only [step, hi, hp, hs, ↓reduceIte] <;> first
          | exact .pure _ _
          | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (receive_bound _ _ _)
      · simp only [step, hi, ↓reduceIte]
        exact .pure _ _

variable [Nonempty P.Seed] [Nonempty P.OutSeed]

def budget (P : Params) (ck : ℕ) : ℕ :=
  max (Fintype.card (P.Row × ZMod 2) * ck + 4) (1 + 3 * reads P)

theorem controller_bound {keyS : ProbComp P.KeyCoins} {ck : ℕ} (hk : IsQueryBounded keyS ck) :
    (controller keyS).IsBounded (budget P ck) := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr ?_, ?_⟩
  · have u := uniform_isQueryBounded
    apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    exact ((u _).bind fun _ => (u _).bind fun _ => (samplePi_isQueryBounded hk).bind fun _ =>
      (u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · intro q cs
    rcases cs with ⟨c,t⟩
    apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    cases t with
    | none =>
      exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0).bind
        (m := 3 * reads P) fun ch =>
          (step_bound c (Warm.start c ch) q).bind (m := 0) fun _ => .pure _ _
    | some s =>
      exact ((step_bound c s q).bind (m := 0) (fun _ => IsCostBounded.pure _ 0)).mono (by omega)

/-- The key challenge is requested once at most. The call ceiling includes the three independent
compressed databases and the possibly refreshed coherent query. -/
theorem compact_bound {keyS : ProbComp P.KeyCoins} {ck : ℕ} (hk : IsQueryBounded keyS ck) :
    (compact keyS).IsBounded (budget P ck * 4 + 3) := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  have htr := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P)
    (B := Parallel.pair (compressedMain P) (compressedBind P)) (a₀ := 0) (b₀ := 0)
    (.pure _ _) (.pure _ _) hm.2 hp.2
  exact (controller_bound hk).comp (keepRight_bound _ (fun _ : KeyQ => Empty) (KeySpec P) htr)

end QromOT.BatchOTq.Compact.ActiveReduction
