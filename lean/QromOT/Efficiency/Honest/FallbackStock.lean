import QromOT.Efficiency.Honest.FallbackRun
import QromOT.Global.Authenticated.Honest.NativeReplay

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFallbackRun

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout Programmable HonestQPTFallback
open ReceiverReal
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

open AuthReceiverReplay AuthReceiverReplayMatch

private theorem allCases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

set_option maxHeartbeats 1600000 in
private theorem handle_party (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS d k C).handle (.inl (.inl (i,x)))).run (((),u),g)) =
      let r := AuthenticatedReal.partyKernel sid encS keyS k C i x u
      pure (r.1, (((),r.2),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl

set_option maxHeartbeats 1600000 in
private theorem handle_routed_input (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS d k C).handle (.inl (.inr (.inl (i,x))))).run (((),u),g)) =
      pure (.inl none, (((),u),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl


def commonStep (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) : ∀ j : AuthenticatedReal.ReplayCommand P,
      AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid →
      PMF (AuthenticatedReal.ReplayReply P j × AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid)
  | .inl (i,x), (u,g) =>
    let out := AuthenticatedReal.partyKernel sid encS keyS k C i x u
    PMF.pure (out.1,out.2,g)
  | .inr (.inl _), (u,g) => PMF.pure (.inl none,u,g)
  | .inr (.inr q), (u,g) =>
    (ProbOracleComp.runWith (realAlgebraic sid (AuthenticatedLayout.unpack g.lookup))
      (scheduleCode sid encS keyS k C d q u) ()).map (fun ((r,u'),_) => (.inr r,u',g))

private abbrev repr (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid → (stock sid encS keyS d k C).State :=
  fun (u,g) => (((),u),g)

private theorem setupLaws (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    SetupLaws (stock sid encS keyS d k C) (repr sid encS keyS d k C) (fun _ => True) := by
  let adv := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)
  refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
  · intro c u g _
    simpa only [repr, id_eq, bankAnswer, answer_lookup] using
      AuthenticatedSetupSteps.handle_eval (bound sid encS keyS d) adv k C c ((),u) g
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (bound sid encS keyS d) adv k C c w ((),u) g

set_option maxHeartbeats 6000000 in
private theorem classicalLaw {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d d' : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P) :
    ClassicalLaw (W := W) (Ref := Ref) (stock sid encS keyS d k C) (repr sid encS keyS d k C)
      (commonStep sid encS keyS d' k C) (fun _ => True) := by
  intro j e u g ρ _
  dsimp only [placeState, repr]
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [commonStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [commonStep, PMF.pure_map]
  · refine (closed_schedule sid encS keyS d d' k C q e u g ρ r).trans ?_
    have h := closed_kernel (W := W) (Ref := Ref) sid encS keyS d' k C q e u g ρ
    refine h.trans ?_
    simp only [commonStep, PMF.map_comp] <;> rfl

set_option maxHeartbeats 6000000 in
/-- The complete initialized native execution is insensitive to the
default table used by the real endpoint. -/
theorem stock_run_pair {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d d' : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).run Y ρ = (stock sid encS keyS d' k C).run Y ρ := by
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall]
  have hInit : (stock sid encS keyS d k C).init.eval = (stock sid encS keyS d' k C).init.eval := rfl
  rw [hInit]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  rcases s with ⟨⟨⟨⟩,u⟩,g⟩
  have h₁ := runFrom_native (stock sid encS keyS d k C) (repr sid encS keyS d k C)
    (setupLaws sid encS keyS d k C) _ (classicalLaw sid encS keyS d d' k C r)
    (fun _ _ _ _ _ _ => trivial) Y (u,g) ρ trivial
  have h₂ := runFrom_native (stock sid encS keyS d' k C) (repr sid encS keyS d' k C)
    (setupLaws sid encS keyS d' k C) _ (classicalLaw sid encS keyS d' d' k C r)
    (fun _ _ _ _ _ _ => trivial) Y (u,g) ρ trivial
  exact h₁.symm.trans h₂

theorem stock_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).run Y ρ = (AuthenticatedReal.stock sid encS keyS k C).run Y ρ := by
  refine (stock_run_pair sid encS keyS d (Classical.choice ‹Nonempty P.Table›) k C r Y ρ).trans ?_
  exact congrArg (fun π => (qgExecMachine (nativeSetup P Sid) (Quantum.GlobalPort.bindTarget π)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)) k C).run Y ρ) (raw_original sid encS keyS)


open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open ReceiverRuntime (Schedule)

/-- Full authenticated execution is unchanged by the explicit default, for
arbitrary scoped adversary and environment and every static corruption. -/
theorem exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (r : RecvCoins P)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (AuthenticatedLayout.SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held sid 2) Position.party C) (AuthenticatedLayout.SetupL P Sid k))
      (Inside (outside (held sid 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (HonestQPTFallback.protocol sid encS keyS d) A C Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) (CertifiedReal.protocol sid encS keyS) A C Z k z := by
  rw [show CertifiedReal.protocol sid encS keyS = CertifiedRealExec.lowerProtocol (AuthenticatedReal.protocol sid encS keyS) from rfl]
  rw [CertifiedRealExec.exec_eq (rawProtocol sid encS keyS d) (nativeSetup P Sid) A C Z k z,
    CertifiedRealExec.exec_eq (AuthenticatedReal.protocol sid encS keyS) (nativeSetup P Sid) A C Z k z]
  rw [AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (rawProtocol sid encS keyS d) A C Z k z,
    AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS) A C Z k z]
  let Z' := AuthenticatedAbsorb.scopedJoint A C Z
  let Y := Quantum.GlobalPort.bindEnv (LG := AuthenticatedLayout.SetupL P Sid) (B := SetupR P)
    (outside (held sid 2) Position.party C) Z'
  exact stock_run sid encS keyS d k C r (Y k z) (Y.init k z)


end QromOT.BatchOT.Global.HonestQPTFallbackRun
