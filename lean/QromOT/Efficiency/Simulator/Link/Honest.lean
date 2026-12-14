import QromOT.Efficiency.Simulator.Link.Receiver
import QromOT.Global.Authenticated.Honest.Cost

/-! # Cost of the passive simulator's physical activations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Receiver.Rows SessionRouting
open PassiveRuntime (Actions advance back step)
open ReceiverHonestProgram (cells get readValue binding first)
open ReceiverPhysicalTrigger (ActionSpec)
open OracleComp (IsCostBounded IsQueryBounded)
open CertifiedSimReceiver (simulate_bound)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed]

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem cells_bound (xs : List P.Addr) (t : P.Table) :
    IsQueryBounded (cells xs t) xs.length := by
  induction xs generalizing t with
  | nil => exact .pure _ _
  | cons x xs ih =>
    simp only [cells, List.length_cons, Nat.add_comm xs.length]
    refine IsCostBounded.bind (n := 1) (m := xs.length) ?_ ?_
    · exact .query _
    · exact fun _ => ih _

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem value_bound {α : Type} (t : P.Table) (S : Finset P.Addr)
    (U : P.Table → Finset P.Addr) (f : P.Table → α) (k : ℕ) (h : ∀ t, (U t).card ≤ k) :
    IsQueryBounded (readValue t S U f) (S.card + k) := by
  unfold readValue
  have h₀ := cells_bound (readOrder S) t
  rw [readOrder_length] at h₀
  refine h₀.bind (m := k) fun t₁ => ?_
  have h₁ := cells_bound (readOrder (U t₁)) t₁
  rw [readOrder_length] at h₁
  exact (h₁.mono (h t₁)).bind (m := 0) fun _ => .pure _ 0

abbrev viewBudget (P : Params) : ℕ := 5 * Fintype.card P.Row + Fintype.card P.Check + 5

omit [DecidableEq Sid] [Nonempty P.Table] in
theorem view_bound (H : RowHiding P) (c : PassiveCoins H) (t : P.Table) :
    IsQueryBounded (PassiveView.readView H c t) (viewBudget P) := by
  unfold PassiveView.readView
  have h₀ := value_bound t (packetReads (firstFlight c.n)) (packetReads₂ (firstFlight c.n))
    (PassiveView.packet H c) _ (packetReads₂_card_le _)
  have hpack := packetReads_card_le (firstFlight c.n)
  have h₁ (x : P.Packet) : IsQueryBounded (binding x) 1 := by
    unfold binding
    refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
    · exact .query _
    · exact fun _ => .pure _ 0
  have h₂ (f : P.Flight1) : IsQueryBounded (first f) 1 := by
    unfold first
    refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
    · exact .query _
    · exact fun _ => .pure _ 0
  have h₃ (r : P.Seed) : (zeroTagReads c.sc.η r).card ≤ 1 + Fintype.card P.Check := by
    unfold zeroTagReads
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp)
      (Finset.card_image_le.trans (by simp)))
  refine IsCostBounded.mono (n := 5 * Fintype.card P.Row + 1 + (1 + (1 + (1 + (1 + Fintype.card P.Check))))) ?_
    (by unfold viewBudget; omega)
  refine (h₀.mono (by omega)).bind (m := 1 + (1 + (1 + (1 + Fintype.card P.Check)))) fun p => ?_
  refine (h₁ p).bind (m := 1 + (1 + (1 + Fintype.card P.Check))) fun h => ?_
  refine (h₂ _).bind (m := 1 + (1 + Fintype.card P.Check)) fun d => ?_
  refine IsCostBounded.bind (n := 1) (m := 1 + Fintype.card P.Check) ?_ ?_
  · exact .query _
  · intro y
    let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
    exact ((value_bound t (zeroTagReads c.sc.η ρ) (fun _ => ∅)
      (fun u => passiveTags u c.sc.η ρ c.W) 0 (fun _ => by simp)).mono
      (by simpa using h₃ ρ)).bind (m := 0) fun _ => .pure _ 0

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem advance_bound (q : ReceiverRuntime.Schedule P) (s : PassiveRuntime.Active P) :
    IsQueryBounded (advance q s) 2 := by
  cases q with
  | read => exact .pure _ _
  | inject => exact .pure _ _
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl <;> cases hp : s.phase <;>
      simp only [advance, hp, back] <;> try exact .pure _ _
    · refine IsCostBounded.bind (n := 1) (m := 1) ?_ ?_
      · exact .query _
      · intro r
        cases r <;> dsimp only <;> try exact .pure _ _
        split
        · exact .pure _ _
        · exact (Machine.isQueryBounded_sample (uniform_isQueryBounded _)).bind
            (m := 0) fun _ => .pure _ 0
    · refine IsCostBounded.bind (n := 1) (m := 1) ?_ ?_
      · exact .query _
      · intro r
        cases r <;> dsimp only <;> try exact .pure _ _
        split
        · exact .pure _ _
        · exact (Machine.isQueryBounded_sample (uniform_isQueryBounded _)).bind
            (m := 0) fun _ => .pure _ 0
    · refine IsCostBounded.bind (n := 1) (m := 1) ?_ ?_
      · exact .query _
      · exact fun _ => .pure _ _

omit [DecidableEq Sid] in
theorem step_bound (H : RowHiding P) (q : ReceiverRuntime.Schedule P) (m : PassiveRuntime.Memory H) :
    IsQueryBounded (step H q m) (viewBudget P + 2) := by
  cases m with
  | active s =>
    simp only [step, pure_bind]
    exact ((advance_bound q s).bind (m := 0) (fun _ => .pure _ 0)).mono (by omega)
  | fresh c =>
    simp only [step]
    have hv := ProbOracleComp.isQueryBounded_simulate_withSamples
      (handler := PassiveRuntime.viewAction) (fun q => by cases q <;> first | exact .query _ | exact .pure _ 1)
      (view_bound H c (Classical.choice ‹Nonempty P.Table›))
    refine hv.bind (m := 2) fun v => ?_
    simp only [pure_bind]
    exact (advance_bound q ⟨v,.keys⟩).bind (m := 0) (fun _ => .pure _ 0)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] in
theorem physical_bound (sid : Sid) (C : Finset (Fin 2)) (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) :
    IsQueryBounded (AuthenticatedHonest.physical sid C q) 4 := by
  rcases q with ⟨g,x⟩ | b
  · unfold AuthenticatedHonest.physical ReceiverBasisRead.readWord
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    refine IsCostBounded.bind (n := 1) (m := 3) ?_ ?_
    · exact .query _
    intro _
    refine IsCostBounded.bind (n := 1) (m := 2) ?_ ?_
    · exact .query _
    intro _
    refine IsCostBounded.bind (n := 1) (m := 1) ?_ ?_
    · exact .query _
    intro _
    refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
    · exact .query _
    · exact fun _ => .pure _ 0
  · unfold AuthenticatedHonest.physical
    refine IsCostBounded.mono (n := 1) ?_ (by decide)
    refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
    · exact .query _
    · exact fun _ => .pure _ 0

abbrev activationBudget (P : Params) : ℕ := (viewBudget P + 2) * 4

omit [DecidableEq Sid] in
theorem redirected_bound (sid : Sid) (C : Finset (Fin 2)) (H : RowHiding P)
    (q : ReceiverRuntime.Schedule P) (m : PassiveRuntime.Memory H) :
    IsQueryBounded (ProbOracleComp.simulate (AuthenticatedHonest.physical sid C) (step H q m))
      (activationBudget P) :=
  simulate_bound (physical_bound sid C) (step_bound H q m) (by decide)

end QromOT.BatchOT.Global.CertifiedSimHonest
