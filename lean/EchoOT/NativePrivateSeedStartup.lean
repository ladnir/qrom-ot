module

public import EchoOT.NativePrivateSeed
import all EchoOT.LocalUC

/-! Before the role starts, the environment can run arbitrarily many
charged activations without invoking the simulator. A private sampler
can be deferred to the first side activation after this prefix. -/

public section

namespace EchoOT.LocalUC.NativePrivateSeed

open Finset ProofInterface HonestSimulation.Role NativeVirtualCoupling
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T U R Seed : Type} [Fintype R] [Fintype Seed]
variable (Z A S : Controller O) (read : S.Memory n → Seed)
variable (M : Endpoint O n T) (V : Seed → Endpoint O n U)
variable (step : Seed → VirtualStepper O n U) (pub : Word)
variable (law : PMF Seed)
variable (L : Retained (R := R) Z S read M pub)
variable (C : ∀ k, Coupling Z A S (R := R) (V k) M (step k) pub)

local notation "Native" => State (R := R) (n := n) Z S
local notation "Logical" => Virtual Z A (R := R) (n := n)

/-- Initialization is checked at local native branch boundaries. A boot
runs an actual silent chain on the side port, exposes the projected
private tape, and relates each conditional residual. The environment
can instead terminate before the role ever gets control. -/
structure Startup where
  related : (Seed → Cursor O n U) → Logical → Cursor O n T → Native → Prop
  environment : ∀ a v s u, related a v s u → s.next = .environment →
    ∀ k, (a k).next = .environment ∧ (a k).envLeft = s.envLeft ∧
      (a k).mail = s.mail ∧ (a k).table = s.table
  environmentResult : ∀ a v s u, related a v s u → s.next = .environment → s.envLeft ≠ 0 →
    let x := Z.read n (frame pub s.mail)
    ∀ o : Z.Outcome n x,
      let v' := envBranch Z A x s.table o v
      let u' := envBranch Z S x s.table o u
      let word := EnvAction.decode (List.ofFn o)
      match envStep M s word with
      | .done b => (∀ k, envStep (V k) (a k) word = .done b) ∧ ‖v'‖ = ‖u'‖
      | .resume s' => ∃ a', (∀ k, envStep (V k) (a k) word = .resume (a' k)) ∧ related a' v' s' u'
  install : ∀ a v s u, related a v s u → s.next = .side →
    ∃ t w, Nonempty (QuietChain Z S M pub s u t w) ∧ L.safe t w ∧
      ∃ conditional : Seed → Native,
        (∀ k, project Z S read k w = (Real.sqrt (law k).toReal : ℂ) • conditional k) ∧
        (∀ k ∈ law.support, (C k).related (a k) v t (conditional k))

set_option maxHeartbeats 400000 in
/-- The exact mixture and the actual initialized simulator have the same
observation. This includes paths on which no private sampling is needed. -/
theorem Startup.accept_eq (F : Startup Z A S read M V step pub law L C)
    (a : Seed → Cursor O n U) (v : Logical) (s : Cursor O n T) (u : Native)
    (same : F.related a v s u) :
    average law (fun k => virtualAccept Z A (V k) (step k) pub (a k) v) =
      accept Z S M pub s u := by
  cases owned : s.next with
  | side =>
    obtain ⟨t,w,⟨chain⟩,ready,conditional,masses,retained⟩ := F.install a v s u same owned
    rw [QuietChain.accept_eq Z S M pub chain]
    exact (accept_sampled Z S read A M V step pub L C t w ready law a v conditional masses retained).symm
  | environment =>
    rw [accept_environment Z S M pub s u owned]
    have aligned k := F.environment a v s u same owned k
    by_cases clock : s.envLeft = 0
    · simp only [clock, ↓reduceIte]
      calc
        _ = average law (fun _ => 0) := congrArg (average law) (funext fun k => by
          obtain ⟨owner,left,_,_⟩ := aligned k
          rw [virtual_environment Z A (V k) (step k) pub (a k) v owner, left, clock, ite_eq_left rfl])
        _ = 0 := average_const law 0
    · simp only [clock, ↓reduceIte]
      let x := Z.read n (frame pub s.mail)
      let f (o : Z.Outcome n x) (k : Seed) :=
        let v' := envBranch Z A x s.table o v
        match envStep (V k) (a k) (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => virtualAccept Z A (V k) (step k) pub t v'
      have each (k : Seed) :
          virtualAccept Z A (V k) (step k) pub (a k) v = ∑ o, f o k := by
        obtain ⟨owner,left,mail,table⟩ := aligned k
        rw [virtual_environment Z A (V k) (step k) pub (a k) v owner, left, mail, table, ite_eq_right clock]
        rfl
      rw [show (fun k => virtualAccept Z A (V k) (step k) pub (a k) v) = fun k => ∑ o, f o k from
        funext each, AdaptiveProof.average_sum]
      apply sum_congr rfl
      intro o _
      have history := F.environmentResult a v s u same owned clock o
      dsimp only at history
      cases fired : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done bit =>
        rw [fired] at history
        obtain ⟨answers,weight⟩ := history
        have toConst (k : Seed) : f o k = if bit then ‖envBranch Z S x s.table o u‖ ^ 2 else 0 := by
          unfold f
          rw [answers]
          dsimp only
          rw [show ‖envBranch Z A x s.table o v‖ = ‖envBranch Z S x s.table o u‖ from weight]
        rw [show f o = fun _ => if bit then ‖envBranch Z S x s.table o u‖ ^ 2 else 0 from funext toConst,
          average_const]
      | resume t =>
        rw [fired] at history
        obtain ⟨a',answers,next⟩ := history
        have smaller := envStep_rank M s _ owned clock fired
        have after (k : Seed) :
            f o k = virtualAccept Z A (V k) (step k) pub (a' k) (envBranch Z A x s.table o v) := by
          unfold f
          rw [answers]
        rw [show f o = fun k => virtualAccept Z A (V k) (step k) pub (a' k) (envBranch Z A x s.table o v) from
          funext after]
        exact Startup.accept_eq F a' _ t _ next
termination_by s.rank
decreasing_by all_goals assumption

end EchoOT.LocalUC.NativePrivateSeed

