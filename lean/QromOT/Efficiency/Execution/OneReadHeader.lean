import QromOT.Efficiency.Execution.OneReadLink
import QromOT.Efficiency.Execution.Resample

/-! # Retaining a fixed classical parameter in a single machine

The stored parameter can contain the challenge and the independent hash
coefficients. Only the initialization law may change when sampling with
strictly bounded random bits. Calls use the original transition unchanged.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrefix

open Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM CertifiedResample

variable {X J O : Type} {L R : J → Type}

abbrev Closed (O : Type) (L R : J → Type) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty L R

def withHeader (G : X → Closed O L R) (draw : ∀ x, ProbComp (G x).State)
    (initial : X) : Closed O L R where
  State := Σ x, (G x).State
  init := Sigma.mk initial <$> draw initial
  handle q := fun ⟨x,m⟩ => (fun (r,m') => (r, ⟨x,m'⟩)) <$> ((G x).handle q).run m

theorem withHeader_run [Wires O] {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (G : X → Closed O L R) (draw : ∀ x, ProbComp (G x).State)
    (x : X) (Y : ProbOracleComp (QPorts V L R) Bool) (ρ : DeviceState (Wires.card V) Ref Unit) :
    (reinit (G x) (draw x)).run Y ρ = (withHeader G draw x).run Y ρ := by
  refine QMachine.run_eq_of_map (reinit (G x) (draw x)) (withHeader G draw x) (fun m => ⟨x,m⟩) ?_ (fun _ _ => rfl) Y ρ
  exact ProbComp.eval_map _ _

theorem withHeader_error [Wires O] {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (G : X → Closed O L R) (draw : ∀ x, ProbComp (G x).State) (x : X) {ε : NNReal}
    (h : CloseTo (G x).init.eval (draw x).eval ε)
    (Y : ProbOracleComp (QPorts V L R) Bool) (ρ : DeviceState (Wires.card V) Ref Unit) :
    Game.advantage ((G x).run Y ρ) ((withHeader G draw x).run Y ρ) ≤ ε := by
  rw [← withHeader_run]
  have hi : InitShift (G x) (reinit (G x) (draw x)) ε := ⟨_,rfl,h⟩
  exact Game.closeTo_iff_advantage_le.mp (hi.run Y ρ)

section Family
variable {H O J : ℕ → Type} {L R : ∀ k, J k → Type}
  (G : ∀ k, H k → Closed (O k) (L k) (R k))
  (draw : ∀ k x, ProbComp (G k x).State)
  (parse : ∀ k, List Bool → H k)

/-- The placeholder initializer is the same algorithm on empty input.
Only the auxiliary-input initializer is reached by the linked test. -/
def held (k : ℕ) (_ : Finset (Fin 0)) := withHeader (G k) (draw k) (parse k [])

def load : Boot (held G draw parse) :=
  fun k w => (withHeader (G k) (draw k) (parse k w)).init

variable [∀ k, Wires (O k)] {F : ℕ → Params} (port : CertifiedSender.KeyReplyPort F)
  (Z : DepQEnvironmentOn L R)

theorem held_run (k : ℕ) (t z : List Bool) (y : CorruptSender.Lattice.Challenge (F k)) :
    readOnlyTest (hosted port Z (load G draw parse) k) k (pack t z) y =
      (withHeader (G k) (draw k) (parse k (pack (port.reply k .challenge y) (pack t z)))).run
        (Z k z) (Z.init k z) := by
  rw [hosted_run]
  rfl

end Family
end QromOT.BatchOT.Global.CertifiedPrefix
