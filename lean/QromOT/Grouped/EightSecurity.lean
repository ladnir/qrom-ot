import QromOT.Grouped.EightProfile
import QromOT.Grouped.EightPublicGame
import QromOT.Grouped.EightBoth

/-! # Authenticated global reduction for eight-way OT

One simulator handles every static corruption set. The two statistical
experiments use the same public, coherent oracle as the actual executions.
The key terms are gaps of specified decision tests. Their time certification
is separate from the query budget of the adversary and environment. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Transcript.MaskGame.Stop (senderCoins receiverLoss receiver_fair)
open SenderGame (OutputSpec CheckSpec ScheduleSize)
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 540000
set_option maxRecDepth 660

variable {Sid AQ AR : Type} {LA : ℕ → AQ → Type} [Fintype Sid] [DecidableEq Sid]

section Controller
variable {S : Suite} (E : S.Encoding Sid) (sid : Sid)
  (enc : ProbComp Coins) (key : ProbComp S.SK)

def controller : E.Controller sid where
  Reg _ := E.Scratch
  machine j C :=
    if C = ∅ then (E.server sid (initial enc key) Sim.honest).machine j C
    else if C = {0} then (E.server sid (SenderGame.init key) SenderGame.step).machine j C
    else if C = {1} then (E.server sid (Split.init enc) Split.step).machine j C
    else (Both.mailbox E sid).machine j C

def simulator (A : E.RealAdv sid AQ AR LA) : E.IdealAdv sid AQ AR LA :=
  Global.AuthenticatedAbsorb.compSim A (controller E sid enc key)
end Controller

variable {S : Suite} (E : (BCH.scheme S).Encoding Sid) (sid : Sid)
    (e : ZMod (Fintype.card Coins) ≃ Coins) {W Ref : Type}
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def honestLoss (Q : ℕ) :=
  let t := Lattice.passiveTest (S := { S with parity := BCH.parity })
    (dec := BCH.decoder) E sid (senderCoins e) Y ρ
  2 * (Fintype.card S.G * (BCH.chargeMean S + (2:ℝ)⁻¹ ^ 289)) +
    Lattice.gap (G := S.G) (t false) + Lattice.gap (G := S.G) (t true) +
    PublicRun.loss (BCH.scheme S) Q ((2:ℝ)⁻¹ ^ 282)

def loss (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) : ℝ :=
  if C = ∅ then honestLoss E sid e Y ρ Q
  else if C = {0} then
    ((Lattice.senderTests (S := { S with parity := BCH.parity }) (dec := BCH.decoder)
      E sid (senderCoins e) Y ρ).map (Lattice.gap (G := S.G))).sum + Lattice.senderLoss Q
  else if C = {1} then receiverLoss (BCH.scheme S) Q c ((2:ℝ)⁻¹ ^ 282)
  else 0

variable {l k m : ℕ} (M : OutputSpec (BCH.scheme S) l)
    (D : CheckSpec (BCH.scheme S) k m) (sch : ScheduleSize (BCH.scheme S) k m)

include M in
theorem both_honest (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (j : ℕ) (z : List Bool) {Q : ℕ} (hg : Fintype.card S.G ≤ 108)
    (hq : OracleComp.IsCostBounded (E.count _) (joint A ∅ Z j z) Q) :
    |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) Lattice.key) A ∅ Z j z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid)
        (Honest.simulator E sid (senderCoins e) Lattice.key A) ∅ Z j z true).toReal| ≤
      honestLoss E sid e (joint A ∅ Z j z) ((joint A ∅ Z).init j z) Q := by
  refine (Lattice.honest_mlwe (S := { S with parity := BCH.parity }) (dec := BCH.decoder)
    E sid (senderCoins e) A Z j z).trans ?_
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (BCH.decoder_bound E sid e) (by norm_num)) le_rfl) le_rfl)
    (PublicRun.public_gap sid E _ _ M (joint_allowed E sid ∅ A Z j z) hq e hg)

/-- The simulator has no access to the environment or its advice. -/
def Reduction : Prop :=
  ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = simulator E sid (senderCoins e) Lattice.key A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
        (j : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ), 0 < c →
        let J := joint A C Z
        OracleComp.IsCostBounded (E.count _) (J j z) Q →
        |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) Lattice.key) A C Z j z true).toReal -
         (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z j z true).toReal| ≤
          loss E sid e (J j z) (J.init j z) C Q c

include M D sch in
theorem global_reduction : Reduction E sid e := by
  intro AQ AR LA A
  refine ⟨simulator E sid (senderCoins e) Lattice.key A,rfl,?_⟩
  intro C Z j z Q c hc
  dsimp only
  intro hq
  have hg : Fintype.card S.G ≤ 108 := (Shape.EightCounts.room (SenderGame.shape sch)).1
  rcases splitC C with rfl|rfl|rfl|rfl
  · simp only [loss,↓reduceIte]
    exact both_honest E sid e M A Z j z hg hq
  · simp only [loss,show ({0} : Finset (Fin 2)) ≠ ∅ by decide,↓reduceIte]
    exact Lattice.sender_bound (S := { S with parity := BCH.parity }) (dec := BCH.decoder)
      E sid (senderCoins e) D M sch A Z j z hq
  · simp only [loss,show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide,↓reduceIte]
    exact receiver_fair E sid hc Lattice.key A Z j z e hg hq
  · simp only [loss,show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,↓reduceIte]
    have h := Both.exactExecution E sid (senderCoins e) Lattice.key j A Z z
    rw [h]
    exact le_of_eq ((congrArg abs (sub_self _)).trans abs_zero)

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
