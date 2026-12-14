import EchoOT.BatchOT.Global.M6HonestQPTSeedBridge
import EchoOT.BatchOT.Global.AuthHonestNativeReplay

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSeedBridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout Programmable
open ReceiverReal
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

open AuthReceiverReplay AuthReceiverReplayMatch

private theorem allCases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

set_option maxHeartbeats 1600000 in
private theorem handle_party (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS seed d k C).handle (.inl (.inl (i,x)))).run (((),u),g)) =
      let r := AuthenticatedReal.partyKernel sid encS keyS k C i x u
      pure (r.1, (((),r.2),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl

set_option maxHeartbeats 1600000 in
private theorem handle_routed_input (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS seed d k C).handle (.inl (.inr (.inl (i,x))))).run (((),u),g)) =
      pure (.inl none, (((),u),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl


private abbrev repr (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid → (stock sid encS keyS seed d k C).State :=
  fun (u,g) => (((),u),g)

private theorem setupLaws (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    SetupLaws (stock sid encS keyS seed d k C) (repr sid encS keyS seed d k C) (fun _ => True) := by
  let adv := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)
  refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
  · intro c u g _
    simpa only [repr, id_eq, bankAnswer, answer_lookup] using
      AuthenticatedSetupSteps.handle_eval (bound sid encS keyS seed d) adv k C c ((),u) g
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (bound sid encS keyS seed d) adv k C c w ((),u) g

set_option maxHeartbeats 2800000 in
private theorem classicalLaw {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) :
    ClassicalLaw (W := W) (Ref := Ref) (stock sid encS keyS seed d k C) (repr sid encS keyS seed d k C)
      (M6HonestQPTFallbackRun.commonStep sid encS keyS d k C) (fun _ => True) := by
  intro j e u g ρ _
  dsimp only [placeState, repr]
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [M6HonestQPTFallbackRun.commonStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [M6HonestQPTFallbackRun.commonStep, PMF.pure_map]
  · have h := closed_kernel (W := W) (Ref := Ref) sid encS keyS seed d k C q e u g ρ
    rw [M6HonestQPTSeed.scheduleCode_eval] at h
    simp only [M6HonestQPTFallbackRun.commonStep, PMF.map_comp]
    exact h

set_option maxHeartbeats 2800000 in
private theorem fallbackLaw {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) :
    ClassicalLaw (W := W) (Ref := Ref) (M6HonestQPTFallbackRun.stock sid encS keyS d k C)
      (fun (u,g) => (((),u),g)) (M6HonestQPTFallbackRun.commonStep sid encS keyS d k C) (fun _ => True) := by
  intro j e u g ρ _
  dsimp only [placeState]
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · have hh :
        (((M6HonestQPTFallbackRun.stock sid encS keyS d k C).handle (.inl (.inl (i,x)))).run (((),u),g)) =
          let r := AuthenticatedReal.partyKernel sid encS keyS k C i x u
          pure (r.1, (((),r.2),g)) := by
      rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl
    erw [QMachine.closedCall_inr, hh, ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
    simp only [M6HonestQPTFallbackRun.commonStep,PMF.pure_map]
  · have hh :
        (((M6HonestQPTFallbackRun.stock sid encS keyS d k C).handle (.inl (.inr (.inl (i,x))))).run (((),u),g)) =
          pure (.inl none, (((),u),g)) := by
      rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl
    erw [QMachine.closedCall_inr, hh, ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
    simp only [M6HonestQPTFallbackRun.commonStep,PMF.pure_map]
  · have h := M6HonestQPTFallbackRun.closed_kernel (W := W) (Ref := Ref) sid encS keyS d k C q e u g ρ
    simp only [M6HonestQPTFallbackRun.commonStep,PMF.map_comp]
    exact h

set_option maxHeartbeats 6000000 in
theorem stock_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS seed d k C).run Y ρ = (M6HonestQPTFallbackRun.stock sid encS keyS d k C).run Y ρ := by
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
  have hInit : (stock sid encS keyS seed d k C).init.eval = (M6HonestQPTFallbackRun.stock sid encS keyS d k C).init.eval := rfl
  rw [hInit]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  rcases s with ⟨⟨⟨⟩,u⟩,g⟩
  let S := M6HonestQPTFallbackRun.stock sid encS keyS d k C
  let repr' : AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid → S.State :=
    fun (u,g) => (((),u),g)
  have hSetup : SetupLaws S repr' (fun _ => True) := by
    let adv := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)
    refine ⟨?_,?_,fun _ _ _ _ _ => trivial⟩
    · intro c u g _
      simpa only [repr',id_eq,bankAnswer,AuthenticatedLayout.answer_lookup] using
        AuthenticatedSetupSteps.handle_eval (M6HonestQPTFallbackRun.bound sid encS keyS d) adv k C c ((),u) g
    · intro c w u g _
      exact AuthenticatedSetupSteps.handle_program (M6HonestQPTFallbackRun.bound sid encS keyS d) adv k C c w ((),u) g
  have h₁ := runFrom_native (stock sid encS keyS seed d k C) (repr sid encS keyS seed d k C)
    (setupLaws sid encS keyS seed d k C) _ (classicalLaw sid encS keyS seed d k C)
    (fun _ _ _ _ _ _ => trivial) Y (u,g) ρ trivial
  have h₂ := runFrom_native S repr' hSetup _ (fallbackLaw sid encS keyS d k C)
    (fun _ _ _ _ _ _ => trivial) Y (u,g) ρ trivial
  exact h₁.symm.trans h₂

end EchoOT.BatchOT.Global.M6HonestQPTSeedBridge
