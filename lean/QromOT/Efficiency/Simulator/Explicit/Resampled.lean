import QromOT.Efficiency.Simulator.Explicit.Controller
import QromOT.Efficiency.Simulator.Resampled

/-! # Reusing the proved finite-width state codec for the explicit simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open HonestQPTState (TapeFields wordCodec wordCodec_width)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid) (d : ∀ k, Defaults (F k))

abbrev explicitController (k : ℕ) :=
  controller sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (d k)

theorem state_eq (k j : ℕ) (C : Finset (Fin 2)) :
    ((CertifiedProfile.controller I sid k).machine j C).State =
      ((explicitController I sid d k).machine j C).State := by
  by_cases h₀ : C = ∅
  · simp [explicitController,controller,CertifiedSimLowerExec.lowerScoped,CertifiedProfile.controller,
      rawController,CertifiedSimLowerController.controller,CertifiedSimBudget.controller,h₀,
      CertifiedSimLowerController.machine,passiveCore,AuthenticatedHonest.simulator]
  by_cases hs : C = {0}
  · simp [explicitController,controller,CertifiedSimLowerExec.lowerScoped,CertifiedProfile.controller,
      rawController,CertifiedSimLowerController.controller,CertifiedSimBudget.controller,hs,
      CertifiedSimLowerController.machine,senderCore,AuthSender.core]
  by_cases hr : C = {1}
  · simp [explicitController,controller,CertifiedSimLowerExec.lowerScoped,CertifiedProfile.controller,
      rawController,CertifiedSimLowerController.controller,CertifiedSimBudget.controller,hr,
      CertifiedSimLowerController.machine,receiverCore,AuthenticatedReceiver.core]
  · simp [explicitController,controller,CertifiedSimLowerExec.lowerScoped,CertifiedProfile.controller,
      rawController,CertifiedSimLowerController.controller,CertifiedSimBudget.controller,h₀,hs,hr,
      CertifiedSimLowerController.machine]

variable (draw : Samplers I sid)

abbrev explicitDraw (k j : ℕ) (C : Finset (Fin 2)) :=
  cast (state_eq I sid d k j C) <$> draw.simulator k j C

abbrev explicitSampledController (k : ℕ) :=
  CertifiedResample.reboot (explicitController I sid d k) (explicitDraw I sid d draw k)

abbrev explicitMachine (k : ℕ) (C : Finset (Fin 2)) :=
  (Quantum.GlobalPort.routeAccess (explicitSampledController I sid d draw k)) k C

set_option maxHeartbeats 2500000 in
theorem explicit_init_compare (k j : ℕ) (C : Finset (Fin 2)) :
    cast (state_eq I sid d k j C) <$> ((CertifiedProfile.controller I sid k).machine j C).init =
      ((explicitController I sid d k).machine j C).init := by
  have h : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  rcases h C with rfl | rfl | rfl | rfl <;> exact id_map _
theorem explicit_init_close (k : ℕ) (C : Finset (Fin 2)) :
    CloseTo ((explicitController I sid d k).machine k C).init.eval
      (explicitDraw I sid d draw k k C).eval (draw.simError k) := by
  rw [← explicit_init_compare I sid d k k C]
  simp only [explicitDraw,ProbComp.eval_map]
  exact (draw.simClose k C).map (cast (state_eq I sid d k k C))
end QromOT.BatchOT.Global.SimQPTExplicit
