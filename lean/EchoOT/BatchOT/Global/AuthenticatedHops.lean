import EchoOT.BatchOT.Global.AuthenticatedQueries
import EchoOT.BatchOT.Global.AuthenticatedFresh
import EchoOT.BatchOT.Global.AuthenticatedIdealPrefix
import EchoOT.BatchOT.Global.AuthenticatedRealPrefix
import EchoOT.BatchOT.Global.AuthenticatedBank
import EchoOT.BatchOT.Global.AuthenticatedBoth

/-! # The two authenticated receiver salt hybrids

The same hosted program issues the direct calls of the adversary and the
environment on both sides. Before the activation that first consumes the
sender's salt, an independent function supplies its binding slice. All other
sessions and all control requests remain live, including during the prefix.

The conclusion retains the distance between the two shadow experiments.
It isolates the two statistical hops from the encrypted-row comparison.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb
open AuthenticatedShadow (shadowRun distance_fresh)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] {LA : ℕ → AQ → Type}

/-- The actual linked A and Z, including any direct calls made by A while
handling a request. Counts evaluations in a single joint program. -/
def PublicQueries (s : Sid) (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA)
    (k : ℕ) (z : List Bool) (Q : ℕ) : Prop :=
  OracleComp.IsCostBounded (portCost AuthenticatedShadow.cost) (joint A {1} Z k z) Q

/-- A setup evaluation consumes one query, independently of the caller's
authenticated position. Writes have their own resource account. -/
def evalCharge : Quantum.ProgrammableRO.Request (Value (P := P)) → ℕ
  | .eval => 1
  | .program _ => 0

/-- It suffices to bound each adversary activation and to charge that amount
for the corresponding environment request, alongside the environment's
direct evaluations. Neither hypothesis refers to the linked program. -/
theorem publicQueries_of_budgets (s : Sid) (A : RealAdv P s AQ AR LA)
    (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool) (a : AQ → ℕ) {Q : ℕ}
    (hA : ∀ q t, OracleComp.IsCostBounded (portCost (direct (evalCharge (P := P))))
      (((A.machine k {1}).handle q).run t) (a q))
    (hZ : OracleComp.IsCostBounded (portCost (includingAdv (evalCharge (P := P)) a)) (Z k z) Q) :
    PublicQueries s A Z k z Q := by
  have h := joint_cost A {1} Z k z (evalCharge (P := P)) a hA hZ
  refine h.of_le ?_
  rintro (_ | _ | ⟨_ | ⟨_, (_ | _)⟩, _⟩) <;> exact le_rfl

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

section Ideal
open AuthenticatedIdealPrefix

def idealShadow (s : Sid) (encS : ProbComp P.EncCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool) :=
  shadowRun (AuthenticatedIdealPrefix.core s encS k) s Prod.snd stop (coins encS) states
    (joint A {1} Z k z) ((joint A {1} Z).init k z)

theorem ideal_hop (s : Sid) (encS : ProbComp P.EncCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : PublicQueries s A Z k z Q) (E : Set Bool) :
    |((idealShadow s encS A Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s encS A) {1} Z k z).toOuterMeasure E).toReal| ≤
      2 * Q / √(Fintype.card P.Salt) := by
  rw [show simulator s encS A = compSim A (core s encS) from rfl,
    AuthenticatedAbsorb.exec_compSim A (core s encS)]
  unfold Quantum.GlobalPort.exec qgExec
  rw [bindEnv_scopedJoint A {1} Z k z]
  exact distance_fresh (AuthenticatedIdealPrefix.core s encS k) s Prod.snd stop allowed
    (fun _ _ h => bank_agreement h) (prefix_steps s encS k) (write_steps s encS k)
    (public_gate s encS k) (coins encS) states table start (init_law s encS k)
    (joint A {1} Z k z) hQ ((joint A {1} Z).init k z) E

end Ideal

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]

section Real
open AuthenticatedRealPrefix

def realShadow (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool) :=
  shadowRun (machine s encS keyS k) s (bank s encS keyS k) (stop s encS keyS k)
    (coins encS k) (states s encS keyS k) (joint A {1} Z k z) ((joint A {1} Z).init k z)

theorem real_hop (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : PublicQueries s A Z k z Q) (E : Set Bool) :
    |((realShadow s encS keyS A Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol s encS keyS)
        A {1} Z k z).toOuterMeasure E).toReal| ≤
      2 * Q / √(Fintype.card P.Salt) := by
  rw [AuthenticatedAbsorb.exec_eq_dummy _ _ A {1} Z k z]
  unfold Quantum.GlobalPort.exec qgExec
  rw [bindEnv_scopedJoint A {1} Z k z]
  exact distance_fresh (machine s encS keyS k) s (bank s encS keyS k)
    (stop s encS keyS k) (allowed s encS keyS k) (fun _ _ h => bank_agrees s encS keyS k h)
    (prefixSteps s encS keyS k) (writeSteps s encS keyS k) (gate s encS keyS k)
    (coins encS k) (states s encS keyS k) table (start s encS keyS k) (init_eval s encS keyS k)
    (joint A {1} Z k z) hQ ((joint A {1} Z).init k z) E

end Real

private theorem four_point {x y s t δ : ℝ}
    (hx : |s - x| ≤ δ) (hy : |t - y| ≤ δ) :
    |x - y| ≤ 2 * δ + |s - t| := by
  rw [abs_sub_comm] at hx
  calc
    _ ≤ |x - s| + |s - y| := abs_sub_le _ _ _
    _ ≤ δ + (|s - t| + δ) := add_le_add hx ((abs_sub_le _ _ _).trans (add_le_add le_rfl hy))
    _ = _ := by ring

/-- The two endpoint hops together, with the remaining middle term explicit.
Q bounds direct evaluations by the joint caller. Time is a separate resource. -/
theorem receiver_salt_hops (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : RealAdv P s AQ AR LA) (Z : Caller P s AQ AR LA) (k : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : PublicQueries s A Z k z Q) (E : Set Bool) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol s encS keyS)
        A {1} Z k z).toOuterMeasure E).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s encS A) {1} Z k z).toOuterMeasure E).toReal| ≤
      4 * Q / √(Fintype.card P.Salt) +
      |((realShadow s encS keyS A Z k z).toOuterMeasure E).toReal -
       ((idealShadow s encS A Z k z).toOuterMeasure E).toReal| := by
  have hr := real_hop s encS keyS A Z k z hQ E
  have hi := ideal_hop s encS A Z k z hQ E
  refine (four_point hr hi).trans ?_
  exact le_of_eq (by ring)

end EchoOT.BatchOT.Global.AuthenticatedReceiver
