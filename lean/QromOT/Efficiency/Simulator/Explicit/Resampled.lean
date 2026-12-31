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

-- Keep the dependent projections together while simplifying the dispatch.
private def initial {O A B : Type} {L I : A → Type} {K E : B → Type}
    (M : QMachine O L I K E) : Σ σ : Type, ProbComp σ := ⟨M.State, M.init⟩

private theorem initial_lower {O A B : Type} {L I : A → Type} {K E : B → Type}
    (M : QMachine O L I K E) :
    initial (CertifiedSimLowerController.machine M) = initial M := rfl

private theorem same_initial (k j : ℕ) (C : Finset (Fin 2)) :
    initial ((CertifiedProfile.controller I sid k).machine j C) =
      initial ((explicitController I sid d k).machine j C) := by
  -- Split the dispatch symbolically, before reducing any concrete Finset equality.
  simp only [explicitController, controller, CertifiedSimLowerExec.lowerScoped,
    CertifiedProfile.controller, rawController, CertifiedSimLowerController.controller,
    CertifiedSimBudget.controller, initial_lower]
  split_ifs <;> rfl

theorem state_eq (k j : ℕ) (C : Finset (Fin 2)) :
    ((CertifiedProfile.controller I sid k).machine j C).State =
      ((explicitController I sid d k).machine j C).State :=
  congrArg Sigma.fst (same_initial I sid d k j C)

private theorem map_initial {A B : Type} {x : ProbComp A} {y : ProbComp B}
    (h : (⟨A, x⟩ : Σ σ : Type, ProbComp σ) = ⟨B, y⟩) (e : A = B) :
    cast e <$> x = y := by
  cases e
  have hxy := eq_of_heq (Sigma.mk.inj h).2
  subst y
  exact id_map _

variable (draw : Samplers I sid)

abbrev explicitDraw (k j : ℕ) (C : Finset (Fin 2)) :=
  cast (state_eq I sid d k j C) <$> draw.simulator k j C

abbrev explicitSampledController (k : ℕ) :=
  CertifiedResample.reboot (explicitController I sid d k) (explicitDraw I sid d draw k)

abbrev explicitMachine (k : ℕ) (C : Finset (Fin 2)) :=
  (Quantum.GlobalPort.routeAccess (explicitSampledController I sid d draw k)) k C

theorem explicit_init_compare (k j : ℕ) (C : Finset (Fin 2)) :
    cast (state_eq I sid d k j C) <$> ((CertifiedProfile.controller I sid k).machine j C).init =
      ((explicitController I sid d k).machine j C).init :=
  map_initial (same_initial I sid d k j C) _

theorem explicit_init_close (k : ℕ) (C : Finset (Fin 2)) :
    CloseTo ((explicitController I sid d k).machine k C).init.eval
      (explicitDraw I sid d draw k k C).eval (draw.simError k) := by
  rw [← explicit_init_compare I sid d k k C]
  simp only [explicitDraw,ProbComp.eval_map]
  exact (draw.simClose k C).map (cast (state_eq I sid d k k C))
end QromOT.BatchOT.Global.SimQPTExplicit
