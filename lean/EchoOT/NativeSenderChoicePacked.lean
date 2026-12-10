module

public import EchoOT.NativeSenderChoiceReadout
public import EchoOT.PackedInstance
public import EchoOT.SenderFirstBound
import all EchoOT.NativeSenderChoiceReadout
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.NativeSenderChoice
import all EchoOT.PackedInstance
import all EchoOT.PackedNativePrefix
import all EchoOT.ProofInterface
import all EchoOT.SenderLWE

/-!
# The actual packed sender experiment at the first LWE endpoint

The measured pre-choice history comes from the native scheduler. The
first flight uses the packed normal key and the shared MR19 table.
The native continuation can fix a dummy opposite address because that
sample has already been consumed when the flight is installed.
-/

public section

namespace EchoOT.NativeSenderChoicePacked

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderChoice NativeSenderChoiceFlight NativeSenderChoiceSuffix
open NativeSenderChoiceReadout NativeReplayTimeline
open SenderProgramming PackedInstance
open scoped BigOperators

attribute [local instance] PackedInstance.Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i) (H : D.oracle.Table i)

noncomputable abbrev Instance := instanceAt p B D ports
noncomputable abbrev Bound := ((Instance p B D ports).routines i A).bind H

variable (ρ : Real.ReceiverTape (Bound p B D ports i A H))
variable (σ : Real.SenderTape (Bound p B D ports i A H))

noncomputable def tape : SenderLWE.Tape (p.q i) (p.rows i) (p.dim i) :=
  (ρ.secret, fun j => ((ρ.error j).1 : ZMod (p.q i)))

omit [∀ i, Fintype (Q i)] in
theorem raw_packedFlight (b : Bool) :
    rawFlight D i (Instance p B D ports) A H ρ b =
      SenderProgramming.flight (K := p.Keys i) (some b) ρ.opposite
        (SenderLWE.normalKey A (tape p B D ports i A H ρ) - (D.tables i H).1 ρ.opposite) := by
  have roMap : (Bound p B D ports i A H).H = (D.tables i H).1 :=
    congrArg Real.Primitives.H (bound_primitives p B D ports i A H)
  unfold rawFlight
  change SenderProgramming.flight (K := p.Keys i) (some b) ρ.opposite
    ((show p.Keys i from (Bound p B D ports i A H).normalKey ρ.secret ρ.error) -
      (show p.Keys i from (Bound p B D ports i A H).H ρ.opposite)) = _
  rw [roMap]
  rfl

variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)

private theorem some_flight_ne_waiting {K : Type} [DecidableEq K] (b : Bool) (a t : K) :
    SenderProgramming.flight (some b) a t ≠ .waiting := by
  simp only [SenderProgramming.flight]
  split <;> simp

abbrev NativeHistory := NativeSenderChoice.Hist (W := W) D i (Instance p B D ports) A Z Adv cap

/-- The reference table fixes a tape type. The continuation binds its verifier to
the live table supplied by the programmed game. -/
noncomputable def referenceTable : D.oracle.Table i :=
  (D.tables i).symm (fun _ => 0, fun _ => B.defaultValue i)

noncomputable def dummySender : Real.SenderTape (Bound p B D ports i A (referenceTable p B D i)) :=
  ((Instance p B D ports).routines i A).senderTape (referenceTable p B D i)
    (Classical.choice (show Nonempty (Real.SenderTape (primitives p B i A)) from
      ⟨Classical.choose (senderTape p B i A).eval.support_nonempty⟩))

def zeroError : (Bound p B D ports i A H).Error :=
  fun _ => ⟨0, by simp⟩

/-- The continuation retains the honest receiver's secret and the measured
controller workspace. The current oracle table is supplied when it resumes. -/
noncomputable def tail (secret : Fin (p.dim i) → ZMod (p.q i)) :=
  continuation (M := NativeHistory p B D ports i A (W := W) Z Adv cap) (R := R)
    D i fits physical logical (suffixBudget D i Z Adv cap)
    (Instance p B D ports) A Z Adv room (referenceTable p B D i)
    ⟨secret, zeroError p B D ports i A (referenceTable p B D i), logical⟩
    (dummySender p B D ports i A)
    (NativeSenderChoice.observe (R := R) D i (Instance p B D ports) A fits Z Adv room cap) id

/-- For each fixed native tape and table, the actual packed real cursor is
the raw first-flight game with the measured choice and a native suffix. -/
theorem native_realAt (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    LocalUC.accept Z Adv ((Instance p B D ports).real i {0} A H) ((Instance p B D ports).publicWord i {0} A)
      { endpoint := Network.initial (ρ,σ)
        table := H
        envLeft := Z.activations.eval i
        sideLeft := Adv.activations.eval i } v =
      SenderProgramming.realAt
        (measuredPrefix D i (Instance p B D ports) A fits Z Adv room cap physical logical v unit)
        (choice (R := R) D i (Instance p B D ports) A fits Z Adv room cap)
        (tail (R := R) p B D ports i A fits Z Adv room cap physical logical ρ.secret)
        (SenderLWE.normalKey A (tape p B D ports i A H ρ)) (D.tables i H) ρ.opposite := by
  let I := Instance p B D ports
  let obs := NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap
  let pick := choice (R := R) D i I A fits Z Adv room cap
  let G₀ := referenceTable p B D i
  let ρ₀ : Real.ReceiverTape (Bound p B D ports i A G₀) := ⟨ρ.secret, zeroError p B D ports i A G₀, logical⟩
  let τ := dummySender p B D ports i A
  let mkey := SenderLWE.normalKey A (tape p B D ports i A H ρ)
  rw [native_raw D i I A H ρ σ Z Adv fits room cap physical logical v unit zCap aCap]
  unfold SenderProgramming.realAt
  apply Finset.sum_congr rfl
  intro h _
  obtain ⟨b, issued⟩ := observe_some (R := R) D i I A fits Z Adv room cap zCap aCap h
  let u := (measuredPrefix D i I A fits Z Adv room cap physical logical v unit).branch (D.tables i H) h
  let ψ := recover (R := R) D i fits Z Adv room physical logical u
  let f := SenderProgramming.flight (K := p.Keys i) (pick h) ρ.opposite (mkey - (D.tables i H).1 ρ.opposite)
  have clocks : ∀ s q, obs h = some (.pending s q) →
    s.envLeft ≤ Z.activations.eval i ∧ s.sideLeft ≤ Adv.activations.eval i := by
    intro t q h
    exact (observe_pending (R := R) D i I A fits Z Adv room cap _ t q h).2
  have padded : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) :=
    branch_lifted D i I A fits Z Adv room cap physical logical H v zCap aCap unit h b issued
  have budgetOf := suffix_within (R := R) D i fits I A Z Adv room G₀ ρ₀ τ H (obs h) f cap zCap aCap clocks
  change ((obs h).map (fun b => rawTail D i I A H ρ σ Z Adv b ψ)).getD 0 =
    (continuation (R := R) D i fits physical logical (suffixBudget D i Z Adv cap) I A Z Adv room G₀ ρ₀ τ obs id).accept
      (D.tables i H) h f u
  rw [padded, continuation_evaluate D i fits physical logical _ I A Z Adv room G₀ ρ₀ τ obs id H h f budgetOf]
  change obs h = some b at issued
  rw [issued]
  cases b with
  | output bit =>
    simp only [Option.map_some, Option.getD_some, rawTail, suffix, Script.evaluate, Result.accepted]
    rw [environmentMemory_norm fits Z Adv room]
    rfl
  | exhausted => simp [rawTail, suffix, Script.evaluate, Result.accepted]
  | pending s q =>
    have yes := (observe_pending (R := R) D i I A fits Z Adv room cap h s q issued).1
    obtain ⟨bit,hbit⟩ := Option.isSome_iff_exists.mp yes
    have selected : pick h = some bit := by
      unfold pick choice
      simp only [obs] at issued
      simp only [issued, Option.bind_some, hbit]
    have packet : f = rawFlight D i I A H ρ bit := by
      unfold f
      rw [selected]
      exact (raw_packedFlight p B D ports i A H ρ bit).symm
    simp only [Option.map_some, Option.getD_some, rawTail, hbit, id_eq]
    have started : rawFlight D i I A H ρ bit ≠ .waiting := by
      change rawFlight D i (Instance p B D ports) A H ρ bit ≠ (Flight.waiting : Flight (p.Keys i))
      rw [raw_packedFlight p B D ports i A H ρ bit]
      exact some_flight_ne_waiting bit _ _
    calc
      _ = resumeScore D i I A G₀ ρ₀ τ Z Adv H s f ψ := by
        rw [packet]
        let err := zeroError p B D ports i A H
        let σ₀ : Real.SenderTape (Bound p B D ports i A H) :=
          ⟨τ.challenge, τ.challengeCoins, τ.proofCoins, τ.messageCoins⟩
        exact (resumeScore_retape_unused D i I A H ρ σ Z Adv H s _ started logical err σ₀ ψ).symm
      _ = _ := (suffix_native D i fits I A Z Adv room G₀ ρ₀ τ H s q f ψ).symm

section Replay

variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

/-- The two-write and LWE games use the native controllers on both sides of
the first-flight cut. Only the live table and the trusted first flight vary. -/
noncomputable def replay : SenderLWE.Replay (p.q i) (p.rows i) (p.dim i) (Q i) (V i)
    (PrefixWork (R := R) D i fits)
    (NativeHistory p B D ports i (0 : p.Matrix i) (W := W) Z Adv cap)
    (Out (R := R) D i fits (suffixBudget D i Z Adv cap)) (D i).answerWidth where
  mr := NativeOracleSchedule.mr D i
  proof := NativeOracleSchedule.proof D i
  initial := attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)
  normalized := by
    unfold attach
    rw [DomainQuery.norm_attach, DomainQuery.norm_attach, environmentMemory_norm fits Z Adv room, unit]
  before A := (measuredPrefix D i (Instance p B D ports) A fits Z Adv room cap physical logical v unit).schedule
  choose A := choice (R := R) D i (Instance p B D ports) A fits Z Adv room cap
  after A coins := tail (R := R) p B D ports i A fits Z Adv room cap physical logical coins.1

theorem replay_pre : (replay p B D ports i fits Z Adv room cap physical logical v unit).pre A =
    measuredPrefix D i (Instance p B D ports) A fits Z Adv room cap physical logical v unit := by
  unfold SenderLWE.Replay.pre replay measuredPrefix PackedNativePrefix.toPrefix attach
  rfl

theorem replay_queryCap (A : p.Matrix i) :
    MeasuredQueries.queries ((replay p B D ports i fits Z Adv room cap physical logical v unit).before A) ≤
      suffixBudget D i Z Adv cap := by
  refine (prefix_queries D i (Instance p B D ports) A fits Z Adv room cap physical logical v unit).le.trans ?_
  change (2 * Z.activations.eval i + Adv.activations.eval i + 1) * (cap + 4) ≤
    (2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap + 4)
  exact Nat.mul_le_mul_right _ (by omega)

end Replay

end EchoOT.NativeSenderChoicePacked
