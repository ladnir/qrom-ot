module

public import QromOT.Security.Receiver.Sim
public import CslibFrontier.Probability.Uniform

/-! # The corrupt-receiver simulator consumes the opposite-tag slice once -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Receiver.Hidden
  QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {R : RowsPart P}

/-- At a fixed packet salt and public seed the hidden table gives a uniform vector of bits. -/
theorem oppositeTags_uniform (η : P.Salt) (ρ : P.Seed) :
    (Probability.PMF.uniformOfFintype (WTab P)).map (fun W j => W (η, ρ, j)) =
      Probability.PMF.uniformOfFintype (P.Check → ZMod 2) :=
  Probability.PMF.uniformOfFintype_map_comp (g := fun j : P.Check => (η, ρ, j))
    (fun _ _ h => congrArg (fun p => p.2.2) h)

/-- For a prefix drawn independently of the hidden table, the salt and seed can depend
on the entire prefix. Every continuation using the selected slice sees the same distribution
with a fresh vector at the transition. -/
theorem oppositeTags_adaptive {α β : Type} (μ : PMF α) (η : α → P.Salt)
    (ρ : α → P.Seed) (K : α → (P.Check → ZMod 2) → PMF β) :
    (Probability.PMF.uniformOfFintype (WTab P)).bind (fun W =>
      μ.bind fun a => K a (fun j => W (η a, ρ a, j))) =
    μ.bind (fun a => (Probability.PMF.uniformOfFintype (P.Check → ZMod 2)).bind (K a)) := by
  rw [PMF.bind_comm]
  congr 1
  funext a
  rw [← oppositeTags_uniform (η a) (ρ a), PMF.bind_map]
  rfl

/-- The two phases following consumption of the hidden tag slice. -/
def afterTags : Receiver.Sim.SPhase P → Prop
  | .wait5 | .done _ => True
  | _ => False

private theorem afterTags_simF5 {V : Type} (s : SimState P R) (f5 : P.Flight5)
    (hs : afterTags s.phase) {u : NetR P × SimState P R}
    (hu : u ∈ OracleComp.support (simF5 (V := V) s f5)) : afterTags u.2.phase := by
  unfold simF5 at hu
  obtain ⟨st, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hu
  split at hu
  · obtain ⟨_, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hu
    obtain ⟨_, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hu
    obtain ⟨o, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hu
    split at hu <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
    · trivial
    · exact hs
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
    exact hs

private theorem afterTags_simSend {V : Type} (s : SimState P R) (m : Flight P)
    (hs : afterTags s.phase) {u : NetR P × SimState P R}
    (hu : u ∈ OracleComp.support (simSend (V := V) s m)) : afterTags u.2.phase := by
  cases hp : s.phase with
  | wait1 | wait3 => simp [hp, afterTags] at hs
  | wait5 | done =>
    cases m <;> simp only [simSend, hp] at hu <;> first
      | exact afterTags_simF5 s _ hs hu
      | obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu; exact hs

/-- A valid third flight in phase `wait3` uses the slice and moves to `wait5`. -/
theorem afterTags_of_third {V : Type} (s : SimState P R) (f1 : P.Flight1) (ρ : P.Seed)
    (hs : s.phase = .wait3 f1) {u : NetR P × SimState P R}
    (hu : u ∈ OracleComp.support (simSend (V := V) s (.f3 ρ))) : afterTags u.2.phase := by
  simp only [simSend, hs] at hu
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
  trivial

/-- Every supported network transition preserves the post-flight-four phases, including
delivery retries, injections, polls and coherent queries. The ideal backdoor responses are
unrestricted. -/
theorem afterTags_simNet (s : SimState P R) (q : NetQ P) (hs : afterTags s.phase)
    {u : RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R}
    (hu : u ∈ OracleComp.support (simNet q s)) : afterTags u.2.phase := by
  cases q with
  | deliver i =>
    simp only [simNet] at hu
    split at hu
    · split at hu
      · obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
        exact afterTags_simSend s _ hs hv
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
        exact hs
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
      exact hs
  | inject i m =>
    simp only [simNet] at hu
    split at hu
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
      exact hs
    · obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
      exact afterTags_simSend {s with rOut := some m} m hs hv
  | read =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu
    exact hs
  | ro q =>
    cases q <;> obtain ⟨_, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hu <;>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hu <;> exact hs

/-- After the third flight has produced flight four, no sequence of supported network
activations can bring the simulator back to a phase that reads another opposite-tag slice. -/
theorem no_second_oppositeTags {V : Type} (s : SimState P R) (f1 : P.Flight1) (ρ : P.Seed)
    (hs : s.phase = .wait3 f1) {u : NetR P × SimState P R}
    (hu : u ∈ OracleComp.support (simSend (V := V) s (.f3 ρ))) {s' : SimState P R}
    (path : Relation.ReflTransGen (fun p p' : SimState P R => ∃ q reply,
      (reply, p') ∈ OracleComp.support (simNet q p)) u.2 s') :
    ∀ f1', s'.phase ≠ .wait3 f1' := by
  have hp := afterTags_of_third s f1 ρ hs hu
  have hlast : afterTags s'.phase := by
    induction path with
    | refl => exact hp
    | tail _ step ih =>
      obtain ⟨q, reply, h⟩ := step
      exact afterTags_simNet _ q ih h
  intro f1' he
  rw [he] at hlast
  exact hlast

end QromOT.BatchOTq.Compact
