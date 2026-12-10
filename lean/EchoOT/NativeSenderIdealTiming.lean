module

public import EchoOT.NativeSenderExtractionEquivalence
public import EchoOT.SenderMachineFlight
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderReceipt
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.SenderBeforeChoice
import all EchoOT.LocalUC
import all EchoOT.Execution
import all EchoOT.Ideal

/-!
# The corrupt sender's first possible ideal synchronization

The ideal scheduler does not activate the simulator when the environment
submits a choice. The environment can poll and query the live table before
it first yields. The immediate first-flight experiment therefore requires
a timing comparison before identifying it with an online simulator.
-/

public section

namespace EchoOT.NativeSenderIdealTiming

open LocalUC NativeReplayScheduler NativeSenderReceipt
open Cslib.Probability.PMF ProofInterface
open scoped BigOperators

variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n)

def chooseWord (b : Bool) : Word :=
  paddedWord (false :: true :: (I.partyInput n pub).encode (.choose b)) 0

def pollWord : Word :=
  paddedWord (false :: true :: (I.partyInput n pub).encode .poll) 0

theorem decode_choice (b : Bool) :
    EnvAction.decode (chooseWord I n pub b) = .party 1 ((I.partyInput n pub).encode (.choose b)) := by
  simp [chooseWord,EnvAction.decode,EnvAction.ofPayload]

theorem decode_poll :
    EnvAction.decode (pollWord I n pub) = .party 1 ((I.partyInput n pub).encode .poll) := by
  simp [pollWord,EnvAction.decode,EnvAction.ofPayload]

abbrev Msg := (I.primitives n pub).Message

def idealInitial (G : O.Table n) (side : ℕ) : Cursor O n (Ideal.State (Msg I n pub)) :=
  { endpoint := Ideal.initial (Msg I n pub) {0}
    table := G
    envLeft := 2
    sideLeft := side }

def idealChosen (G : O.Table n) (side : ℕ) (b : Bool) : Cursor O n (Ideal.State (Msg I n pub)) :=
  { idealInitial I n pub G side with
      endpoint := (Ideal.inputStep 1 (.choose b) (Ideal.initial (Msg I n pub) {0})).2
      mail := .reply []
      envLeft := 1 }

/-- The first real word activation uses the honest party-one port and
leaves control with the environment. Both the side clock and table persist. -/
theorem choose_then_poll_ideal (G : O.Table n) (side : ℕ) (b : Bool) :
    envStep (I.ideal n {0} pub) (idealInitial I n pub G side) (EnvAction.decode (chooseWord I n pub b)) =
      .resume (idealChosen I n pub G side b) ∧
    envStep (I.ideal n {0} pub) (idealChosen I n pub G side b) (EnvAction.decode (pollWord I n pub)) =
      .resume {idealChosen I n pub G side b with envLeft := 0, mail := .reply []} := by
  cases b <;>
    simp only [decode_choice,decode_poll,envStep,routeWord,call,Ideal.inputStep,Ideal.initial,
      LocalUC.Instance.ideal,Execution.ideal,Execution.route,Finset.mem_singleton,show (1 : Fin 2) ≠ 0 by decide,
      (I.partyInput n pub).decode_encode,↓reduceIte,Prod.map,encodeReply,acknowledge,idealInitial,idealChosen] <;> exact ⟨rfl,rfl⟩

def beforeChoice (side : ℕ) : Snapshot (SenderBeforeChoice.Short I n pub) :=
  { endpoint := {}
    envLeft := 2
    sideLeft := side }

/-- On a collision the immediate macro installs an abort for a poll in the
very next environment activation. The physical ideal trace above cannot
produce that response before any simulator activation. -/
theorem choose_then_poll_collision (G : O.Table n) (side : ℕ) :
    let cut := collisionSnapshot I n pub (beforeChoice I n pub side)
    envStep (endpoint I n pub) (cut.restore G) (EnvAction.decode (pollWord I n pub)) =
      .resume {cut.restore G with
        endpoint := {cut.endpoint with output := none}
        envLeft := 0
        mail := .reply (true :: (I.partyOutput n pub).encode .aborted)} := by
  simp only [decode_poll,envStep,routeWord,call,endpoint,NativeSenderReceipt.route,Execution.route,
    (I.partyInput n pub).decode_encode,
    Finset.mem_singleton,show (1 : Fin 2) ≠ 0 by decide,↓reduceIte,party,Prod.map,encodeReply,acknowledge,
    collisionSnapshot,beforeChoice,Snapshot.restore]
  rfl

theorem poll_replies_distinct :
    Mail.reply [] ≠ .reply (true :: (I.partyOutput n pub).encode .aborted) := by
  intro h
  cases h

section Collision

open ReceiverPrefix SenderLWE
variable {q rows dim : ℕ} [Fact q.Prime]

theorem labelled_collision_probability (noise : PMF (ZMod q)) :
    (average (seedLaw (N := rows) (n := dim) noise) fun z =>
      average (seedLaw (N := rows) (n := dim) noise) fun o =>
        if z.2 = o.2 then (1 : ℝ) else 0) = ((q : ℝ) ^ rows)⁻¹ := by
  classical
  have one (a : Key q rows) :
      (average (seedLaw (N := rows) (n := dim) noise) fun o =>
        if a = o.2 then (1 : ℝ) else 0) = ((q : ℝ) ^ rows)⁻¹ := by
    rw [SenderLWE.seedLaw,AdaptiveProof.average_bind]
    simp only [AdaptiveProof.average_map,AdaptiveProof.average_uniform]
    have unique : (𝔼 x : Key q rows, if a = x then (1 : ℝ) else 0) =
        ((q : ℝ) ^ rows)⁻¹ := by
      have card : Fintype.card (Key q rows) = q ^ rows := by simp [Key,ZMod.card]
      simp [card]
    simp_rw [unique]
    exact average_const _ _
  simp_rw [one]
  exact average_const _ _

end Collision

end EchoOT.NativeSenderIdealTiming
