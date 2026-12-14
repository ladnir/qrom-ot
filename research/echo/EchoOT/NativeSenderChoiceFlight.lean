module

public import EchoOT.NativeSenderChoice
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeReplayCuts
import all EchoOT.SenderBeforeChoice
import all EchoOT.Real

/-!
# Finish the honest choice and resume the native suffix

The selected branch installs the first flight on the existing network
cursor, then resumes with the original clocks and residual quantum
workspace. The suffix may be bound to a new table after programming.
-/

public section

namespace EchoOT.NativeSenderChoiceFlight

open Cslib.Quantum LocalUC NativeReplay NativeReplayScheduler NativeSenderChoice
open SenderProgramming
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

theorem decode_native (s : Snapshot (Short D i I pub)) (q : Request) :
    honestChoice I i pub G
      (HonestSimulation.cursorMap (SenderBeforeChoice.native ((I.routines i pub).bind G) ρ σ) (s.restore G)) q =
      decode D i I pub q := by
  cases q with
  | environment cmd =>
    cases cmd with
    | party j word =>
      by_cases hj : j = 1
      · subst j
        cases h : (I.partyInput i pub).decode word with
        | none => simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h, honestChoice,
            HonestSimulation.cursorMap, Snapshot.restore, SenderBeforeChoice.native]
        | some x => cases x <;> simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h,
            SenderBeforeChoice.cut, honestChoice, HonestSimulation.cursorMap, Snapshot.restore, SenderBeforeChoice.native]
      · cases h : (I.partyInput i pub).decode word with
        | none => simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h, honestChoice, hj]
        | some x => cases x <;> simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h,
            SenderBeforeChoice.cut, honestChoice, hj]
    | _ => rfl
  | side cmd =>
    cases cmd with
    | party j word => cases h : (I.partyInput i pub).decode word <;>
        simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h, SenderBeforeChoice.cut, honestChoice]
    | schedule word => cases h : (I.realQuery i pub).decode word <;>
        simp [decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, h, SenderBeforeChoice.cut, honestChoice]
    | _ => rfl

/-- The fully routed cursor retains previously queued traffic and the
original private tapes. The new table governs both native query ports
and the honest receiver's later verification. -/
noncomputable def install (G' : D.oracle.Table i) (s : Snapshot (Short D i I pub))
    (p : Flight (I.K i)) : RealCursor I i pub G' :=
  let bound := (I.routines i pub).bind G'
  let r : Real.ReceiverTape bound := ⟨ρ.secret,ρ.error,ρ.opposite⟩
  let t : Real.SenderTape bound := ⟨σ.challenge,σ.challengeCoins,σ.proofCoins,σ.messageCoins⟩
  { endpoint := resumeFlight (SenderBeforeChoice.native bound r t s.endpoint) p
    table := G'
    next := s.next
    mail := .reply []
    envLeft := s.envLeft - 1
    sideLeft := s.sideLeft }

def rawFlight (b : Bool) : Flight (I.K i) :=
  letI := I.group i
  letI := I.eqKey i
  let P := (I.routines i pub).bind G
  flight (some b) ρ.opposite (P.normalKey ρ.secret ρ.error - P.H ρ.opposite)

theorem install_raw (s : Snapshot (Short D i I pub)) (q : Request) (b : Bool)
    (issued : decode D i I pub q = some b) :
    q.route (I.real i {0} pub G)
      (HonestSimulation.cursorMap (SenderBeforeChoice.native ((I.routines i pub).bind G) ρ σ) (s.restore G)) =
      .resume (install D i I pub G ρ σ G s (rawFlight D i I pub G ρ b)) := by
  have atPort := decode_native D i I pub G ρ σ s q
  rw [issued] at atPort
  rw [route_honestChoice I i pub G _ q b atPort]
  have receiver : (⟨ρ.secret,ρ.error,ρ.opposite⟩ : Real.ReceiverTape ((I.routines i pub).bind G)) = ρ :=
    by cases ρ; rfl
  have sender : (⟨σ.challenge,σ.challengeCoins,σ.proofCoins,σ.messageCoins⟩ :
      Real.SenderTape ((I.routines i pub).bind G)) = σ := by cases σ; rfl
  simp only [install, rawFlight, receiver, sender, HonestSimulation.cursorMap, Snapshot.restore]
  rfl

variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

noncomputable def resumeScore (G' : D.oracle.Table i) (s : Snapshot (Short D i I pub))
    (p : Flight (I.K i)) (v : World Z A (R := R) i) : ℝ :=
  LocalUC.accept Z A (I.real i {0} pub G') (I.publicWord i {0} pub)
    (install D i I pub G ρ σ G' s p) v

theorem continue_raw (s : Snapshot (Short D i I pub)) (q : Request) (b : Bool)
    (issued : decode D i I pub q = some b) (v : World Z A (R := R) i) :
    NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
      (actualLeaf D i I pub G ρ σ (.pending s q)) v =
      resumeScore D i I pub G ρ σ Z A G s (rawFlight D i I pub G ρ b) v := by
  have atPending : actualLeaf D i I pub G ρ σ (.pending s q) =
    .pending (HonestSimulation.cursorMap (SenderBeforeChoice.native ((I.routines i pub).bind G) ρ σ)
      (s.restore G)) q := by
    unfold actualLeaf
    rfl
  rw [atPending]
  simp only [NativeReplay.native, resumeScore]
  rw [install_raw D i I pub G ρ σ s q b issued]

noncomputable def rawTail (b : StartResult D i I pub) (v : World Z A (R := R) i) : ℝ :=
  match b with
  | .output bit => if bit then ‖v‖ ^ 2 else 0
  | .exhausted => 0
  | .pending s q =>
    match decode D i I pub q with
    | some bit => resumeScore D i I pub G ρ σ Z A G s (rawFlight D i I pub G ρ bit) v
    | none =>
      NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (actualLeaf D i I pub G ρ σ (.pending s q)) v

theorem rawTail_native (b : StartResult D i I pub) (v : World Z A (R := R) i) :
    rawTail D i I pub G ρ σ Z A b v =
      NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (actualLeaf D i I pub G ρ σ b) v := by
  cases b with
  | output bit | exhausted => rfl
  | pending s q =>
    cases selected : decode D i I pub q with
    | none => simp only [rawTail,selected]
    | some bit =>
      simp only [rawTail,selected]
      exact (continue_raw D i I pub G ρ σ Z A s q bit selected v).symm

private theorem native_zero (b : Leaf D.oracle i (Actual D i I pub G)) :
    NativeReplay.native (R := R) Z A (I.real i {0} pub G) (I.publicWord i {0} pub) b 0 = 0 := by
  cases b with
  | output bit => cases bit <;> simp [NativeReplay.native]
  | exhausted => rfl
  | pending t q =>
    cases routed : q.route (I.real i {0} pub G) t with
    | done b => cases b <;> simp [NativeReplay.native,routed]
    | resume u =>
      simp only [NativeReplay.native,routed]
      have bounds := LocalUC.accept_bounds Z A (I.real i {0} pub G) (I.publicWord i {0} pub) u
        (0 : World Z A (R := R) i)
      exact le_antisymm (by simpa using bounds.2) bounds.1

variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z A i W) (cap : ℕ) (physical : D.oracle.Address i) (logical : K i)
variable [∀ j, DecidableEq (K j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (Q j)]

/-- The actual native real experiment factors at the measured choice. It
runs the raw first-flight formula and resumes the same native observer on
the same quantum branch. The unissued histories keep their own result. -/
theorem native_raw (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap) :
    LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        { endpoint := Network.initial (ρ,σ)
          table := G
          envLeft := Z.activations.eval i
          sideLeft := A.activations.eval i } v =
      ∑ h : Hist (W := W) D i I pub Z A cap,
        ((observe (R := R) D i I pub fits Z A room cap h).map
          (fun b => rawTail D i I pub G ρ σ Z A b
            (recover (R := R) D i fits Z A room physical logical
              ((measuredPrefix D i I pub fits Z A room cap physical logical v unit).branch (D.tables i G) h)))).getD 0 := by
  rw [← choicePrefix_score (R := R) I i pub G Z A]
  rw [prefix_evaluate D i I pub fits Z A room cap physical logical G ρ σ v unit zCap aCap
    (NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub))
    (native_zero (R := R) D i I pub G Z A)]
  exact Finset.sum_congr rfl (fun h _ => by simp only [rawTail_native])

end EchoOT.NativeSenderChoiceFlight
