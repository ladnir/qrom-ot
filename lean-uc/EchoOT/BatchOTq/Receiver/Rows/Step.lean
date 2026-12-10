module

public import EchoOT.BatchOTq.Receiver.Rows.Shift
public import EchoOT.BatchOTq.Receiver.Rows.Hiding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.SampleSwap

/-!
# Step 4: one row, and the telescope

`swap_step`: the rows world `R` and the middle world for row `i` differ in one activation, flight 4
(`QMachine.abs_sub_run_le_of_swapOnce`). The potential is `rowPot H i`, the score of row `i` at
the recorded flight 1 (`score H T f1 i`, `0` before flight 1); the flight-4 activations are
`score`-close (`f4_close`). The bound is the expectation of `rowPot H i` over the final state of
the rows world `R` (`rowExp`).

`row_step`: for `i ∉ R`, through `Wmid R i = Wmid (insert i R) i` (`shift_step`),

  `|Pr Wrows R − Pr Wrows (insert i R)| ≤ rowExp R i + rowExp (insert i R) i`.

`telescope`: if every `rowExp R i` is at most `B`, then
`|Pr Wrows ∅ − Pr Wrows R| ≤ |R| · 2B`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability EchoOT.BatchOTq.Receiver.Bind

open scoped ENNReal

variable {P : Params} [Nonempty P.Offset]

/-! ### The potential -/

/-- After flight 4. -/
def RState.late (s : RState P) : Prop :=
  match s.phase with
  | .wait5 _ _ _ => True
  | .done _ _ => True
  | _ => False

/-- **The potential of row `i`**: the score of row `i` at the recorded flight 1, `0` before
flight 1. -/
noncomputable def rowPot (H : RowHiding P) (i : P.Row) (s : RState P) : ℝ≥0∞ :=
  match s.phase.f1? with
  | some f1 => ENNReal.ofReal (score H s.T f1 i)
  | none => 0

theorem score_le_one (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row) :
    score H T f1 i ≤ 1 := by
  have h : ∀ h, meanD H T f1 i h ≤ 1 := fun h =>
    Finset.expect_le Finset.univ_nonempty fun D₀ _ =>
      Finset.expect_le Finset.univ_nonempty fun D₁ _ => H.dist_le_one _ _ _ _ _
  exact (min_le_left _ _).trans (h 0)

theorem rowPot_le_one (H : RowHiding P) (i : P.Row) (s : RState P) : rowPot H i s ≤ 1 := by
  unfold rowPot
  split
  · exact ENNReal.ofReal_le_one.2 (score_le_one H _ _ i)
  · exact zero_le_one

/-- The expectation of the potential of row `i` over the final state of a row world. -/
noncomputable def rowExp {α : Type} (H : RowHiding P) (i : P.Row) (μ : PMF (α × RState P)) : ℝ :=
  (∑' x, μ x * rowPot H i x.2).toReal

theorem tsum_rowPot_ne_top {α : Type} (H : RowHiding P) (i : P.Row) (μ : PMF (α × RState P)) :
    ∑' x, μ x * rowPot H i x.2 ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← μ.tsum_coe]
  exact tsum_le_tsum fun x => mul_le_of_le_one_right' (rowPot_le_one H i x.2)

/-! ### After flight 4 the sender keeps flight 1 -/

omit [Nonempty P.Offset] in
theorem rStep_late (s : RState P) (m : Flight P) (hs : s.late) :
    (rStep s m).2.late ∧ (rStep s m).2.phase.f1? = s.phase.f1? ∧ (rStep s m).2.T = s.T := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => exact hs.elim
  | wait3 f1 => exact hs.elim
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => exact ⟨hs, rfl, rfl⟩
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6
        · simp [rStep, rSendC, rOnF5, h6, RState.late, RPhase.f1?]
        · simp [rStep, rSendC, rOnF5, h6, RState.late, RPhase.f1?]
    | _ => exact ⟨hs, rfl, rfl⟩
  | done f1 Δ => cases m <;> exact ⟨hs, rfl, rfl⟩

omit [Nonempty P.Offset] in
/-- A classical network call either does not call the sender, or calls it once, from a state with
the same phase and table. -/
theorem rNetP_cases (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : RState P) :
    (∃ x : NetR P × RState P, x.2 = s ∧
      ∀ send : RState P → Flight P → ProbComp (NetR P × RState P), rNetP send q s = pure x) ∨
    ∃ s' m, s'.phase = s.phase ∧ s'.T = s.T ∧
      ∀ send : RState P → Flight P → ProbComp (NetR P × RState P), rNetP send q s = send s' m := by
  rcases q with j | j | ⟨j, m⟩ | c
  · by_cases hj : j = 0
    · rcases hr : s.rOut with _ | m
      · exact Or.inl ⟨(none, s), rfl, fun send => by simp [rNetP, hj, hr]⟩
      · exact Or.inr ⟨s, m, rfl, rfl, fun send => by simp [rNetP, hj, hr]⟩
    · exact Or.inl ⟨(none, s), rfl, fun send => by simp [rNetP, hj]⟩
  · exact Or.inl ⟨(if j = 0 then s.out else s.rOut, s), rfl, fun send => rfl⟩
  · by_cases hj : j = 0
    · exact Or.inl ⟨(none, s), rfl, fun send => by simp [rNetP, hj]⟩
    · exact Or.inr ⟨{ s with rOut := some m }, m, rfl, rfl, fun send => by simp [rNetP, hj]⟩
  · exact absurd rfl (hq c)

/-! ### The swap -/

section Swap

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins) (H : RowHiding P)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

omit [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] in
theorem rowWorld_handle_net' (init : ProbComp (RState P))
    (send : RState P → Flight P → ProbComp (NetR P × RState P)) (q : NetQ P)
    (hq : ∀ c, q ≠ .ro c) (s : RState P) :
    ((rowWorld P init send).handle (.inr (.inr q))).run s =
      ProbOracleComp.sample ((fun r => (Sum.inr r.1, r.2)) <$> rNetP send q s) := by
  rw [ProbOracleComp.sample_map]
  rcases q with j | j | ⟨j, m⟩ | c
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (hq c)

theorem Wrows_net (R : Finset P.Row) (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : RState P) :
    StateT.run (σ := RState P) ((Wrows P encS R).handle (.inr (.inr q))) s =
      ProbOracleComp.sample ((fun r => (Sum.inr r.1, r.2)) <$>
        rNetP (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))) q s) :=
  rowWorld_handle_net' _ _ q hq s

theorem Wmid_net (R : Finset P.Row) (i : P.Row) (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : RState P) :
    StateT.run (σ := RState P) ((Wmid P encS H R i).handle (.inr (.inr q))) s =
      ProbOracleComp.sample ((fun r => (Sum.inr r.1, r.2)) <$>
        rNetP (rSendWith (lazyF4 (encDflt encS) (midCts encS H R i))) q s) :=
  rowWorld_handle_net' _ _ q hq s

/-- After flight 4, and the potential has not decreased since `s`. -/
def lateInv (H : RowHiding P) (i : P.Row) (s s' : RState P) : Prop :=
  s'.late ∧ rowPot H i s ≤ rowPot H i s'

/-- The potential is kept, and stays fired, after flight 4. -/
theorem keep_late (R : Finset P.Row) (i : P.Row) (q : (Fin 2 × BatchInput P) ⊕
    RoutedNetQ 2 (BatchInput P) (NetQ P)) (s : RState P) (hs : s.late) :
    KKeep (Wrows P encS R) (lateInv H i s) q s := by
  intro τ oracle t
  have hpot : ∀ s' : RState P, s'.phase.f1? = s.phase.f1? → s'.T = s.T →
      rowPot H i s ≤ rowPot H i s' := by
    intro s' h1 hT
    unfold rowPot
    rw [h1, hT]
  rcases q with ⟨j, x⟩ | y | q
  · refine keep_pure (Wrows P encS R) (lateInv H i s) (.inl (j, x)) s (rInput j x s).1
      (rInput j x s).2 rfl ?_ oracle t
    have hph : (rInput j x s).2.phase = s.phase ∧ (rInput j x s).2.T = s.T := by
      obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
      by_cases hj : j = 0
      · subst hj
        cases x <;> cases msgs <;> exact ⟨rfl, rfl⟩
      · simp [rInput, hj]
    refine ⟨?_, hpot _ (by rw [hph.1]) hph.2⟩
    unfold RState.late
    rw [hph.1]
    exact hs
  · exact keep_pure (Wrows P encS R) (lateInv H i s) (.inr (.inl y)) s (Sum.inl none) s rfl
      ⟨hs, le_rfl⟩ oracle t
  · by_cases hq : ∃ c, q = .ro c
    · obtain ⟨c, rfl⟩ := hq
      rcases c with _ | _
      · exact keep_query (Wrows P encS R) (lateInv H i s) (.inr (.inr (.ro .mainQuery))) s
          (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) rfl ⟨hs, le_rfl⟩ oracle t
      · exact keep_query (Wrows P encS R) (lateInv H i s) (.inr (.inr (.ro .bindQuery))) s
          (bindGateOp P s.Hb Function.Embedding.inr) (Sum.inr none) rfl ⟨hs, le_rfl⟩ oracle t
    · push Not at hq
      refine keep_sample (Wrows P encS R) (lateInv H i s) (.inr (.inr q)) s Sum.inr
        (rNetP (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))) q s) ?_ ?_ oracle t
      · exact (Wrows_net encS R q hq s).trans (ProbOracleComp.sample_map _ _)
      · rcases rNetP_cases q hq s with ⟨x, hx, h⟩ | ⟨s', m, hph, hT, h⟩
        · rw [h]
          intro y hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
          rw [hx]
          exact ⟨hs, le_rfl⟩
        · have hs' : s'.late := by unfold RState.late; rw [hph]; exact hs
          have hm : ∀ f1 ρ, s'.phase = .wait3 f1 → m ≠ .f3 ρ := by
            intro f1 ρ h
            rw [hph] at h
            unfold RState.late at hs
            rw [h] at hs
            exact hs.elim
          rw [h, rSendWith_step _ s' m hm]
          intro y hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
          obtain ⟨h1, h2, h3⟩ := rStep_late s' m hs'
          exact ⟨h1, hpot _ (h2.trans (by rw [hph])) (h3.trans hT)⟩

/-- **The swap of one activation**: the rows world `R` and the middle world for row `i`. -/
theorem swap_step (hS : encS.eval = P.encLaw) (R : Finset P.Row) (i : P.Row)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wrows P encS R).run Y ρ).toOuterMeasure S).toReal -
        (((Wmid P encS H R i).run Y ρ).toOuterMeasure S).toReal| ≤
      rowExp H i ((Wrows P encS R).runState Y ρ) := by
  refine QMachine.abs_sub_run_le_of_swapOnce (σ := RState P) (init := initR P encS)
    (h₁ := (Wrows P encS R).handle) (h₂ := (Wmid P encS H R i).handle) RState.late
    (rowPot H i) (rowPot H i) ?_ ?_ Y ρ S (tsum_rowPot_ne_top H i _)
  · intro q s
    rcases q with ⟨j, x⟩ | y | q
    · exact Or.inl rfl
    · exact Or.inl rfl
    · by_cases hq : ∃ c, q = .ro c
      · obtain ⟨c, rfl⟩ := hq
        rcases c with _ | _ <;> exact Or.inl rfl
      · push Not at hq
        rw [Wrows_net encS R q hq s, Wmid_net encS H R i q hq s]
        rcases rNetP_cases q hq s with ⟨x, -, h⟩ | ⟨s', m, hph, hT, h⟩
        · exact Or.inl (by rw [h, h])
        · rw [h, h]
          rcases f4_or s' m with ⟨f1, ρ', hph', rfl⟩ | hm
          · right
            rw [rSendWith_f4 _ s' f1 ρ' hph', rSendWith_f4 _ s' f1 ρ' hph']
            have hs3 : s.phase = .wait3 f1 := hph.symm.trans hph'
            refine ⟨?_, _, _, rfl, rfl, ?_, ?_⟩
            · unfold RState.late
              rw [hs3]
              exact id
            · have hδ : rowPot H i s = ENNReal.ofReal (score H s'.T f1 i) := by
                unfold rowPot
                rw [hs3, hT]
                rfl
              rw [hδ, ProbComp.eval_map, ProbComp.eval_map]
              exact (f4_close H encS hS _ R i s' f1 ρ').map _
            · intro x hx
              simp only [lazyF4, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hx
              obtain ⟨y, ⟨_, -, _, -, _, -, _, -, rfl⟩, rfl⟩ := hx
              refine ⟨trivial, le_of_eq ?_⟩
              unfold rowPot
              rw [hs3, ← hT]
              rfl
          · exact Or.inl (by rw [rSendWith_eq _ _ s' m hm])
  · intro q s hs τ oracle t x hx
    exact keep_late encS H R i q s hs oracle t x.1.1 x.1.2 x.2 hx

/-! ### One row -/

/-- **One row** (`i ∉ R`): the rows worlds `R` and `insert i R` are close, by the expectations
of the potential of row `i` over both. -/
theorem row_step (hS : encS.eval = P.encLaw) (R : Finset P.Row) (i : P.Row) (hi : i ∉ R)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wrows P encS R).run Y ρ).toOuterMeasure S).toReal -
        (((Wrows P encS (insert i R)).run Y ρ).toOuterMeasure S).toReal| ≤
      rowExp H i ((Wrows P encS R).runState Y ρ) +
        rowExp H i ((Wrows P encS (insert i R)).runState Y ρ) := by
  have h₁ := swap_step encS H hS R i Y ρ S
  have h₂ := swap_step encS H hS (insert i R) i Y ρ S
  rw [shift_step P H i encS R hi Y ρ] at h₂
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- **The telescope**: if every expected potential is at most `B`, the rows worlds `∅` and `R`
are `|R| · 2B`-close. -/
theorem telescope (hS : encS.eval = P.encLaw) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (B : ℝ)
    (hB : ∀ R i, rowExp H i ((Wrows P encS R).runState Y ρ) ≤ B) (R : Finset P.Row) :
    |(((Wrows P encS ∅).run Y ρ).toOuterMeasure S).toReal -
        (((Wrows P encS R).run Y ρ).toOuterMeasure S).toReal| ≤ R.card * (2 * B) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add ih ?_)
    refine (row_step encS H hS R i hi Y ρ S).trans ?_
    linarith [hB R i, hB (insert i R) i]

end Swap

end EchoOT.BatchOTq.Receiver.Rows
