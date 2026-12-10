module

public import EchoOT.NativeImplementationReceiverTape
public import EchoOT.NativeImplementationReceiverProbability
public import EchoOT.NativeImplementationReceiverMacro
public import EchoOT.AdaptiveProof
import all EchoOT.NativeImplementationReceiverTape

/-! The quantum proof-tape sampler pays its declared error once, even when
the sampled tape is reused throughout the receiver's interaction. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance NativeVirtualCoupling Cslib.Probability.PMF
open ProofInterface (average)
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D)
  {codes : ProofInterface.Codecs p.Matrix Q V (PackedReceiverPorts.Stmt p)
    (PackedReceiverPorts.Witness p) Proof PC SC} {proverError simError : ℕ → NNReal}
  (eff : ProofInterface.Efficient codes B.proofSystem proverError simError)
  (i : ℕ) (pub : p.Matrix i) [Fintype (SC i)]

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i pub
local notation "C0" => uniformOfFintype (Real.Branches (Real.Primitives.Challenge P))
local notation "C1" => uniformOfFintype (Real.Branches (Real.Primitives.ChallengeCoins P))
local notation "C2" => uniformOfFintype (Real.Branches (Real.Primitives.MessageCoins P))

@[instance_reducible] def tapeFinite : Fintype (ReceiverMachine.Tape (primitives p B i pub) (SC i)) :=
  Fintype.ofEquiv _
    ({ toFun := fun x : Real.Branches (P).Challenge ×
          Real.Branches (P).ChallengeCoins × (SC i × Real.Branches (P).MessageCoins) =>
        ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
       invFun := fun x => (x.echoes,x.challengeCoins,x.proofCoins,x.payloadCoins)
       left_inv := fun x => by rcases x with ⟨_,_,_,_⟩; rfl
       right_inv := fun x => by cases x; rfl } : _ ≃ ReceiverMachine.Tape (primitives p B i pub) (SC i))

/-- The only replaceable randomness is the proof simulator's tape. -/
noncomputable def tapeWith (drawProof : PMF (SC i)) :
    PMF (ReceiverMachine.Tape (primitives p B i pub) (SC i)) :=
  (C0).bind fun e => (C1).bind fun c => drawProof.bind fun π => (C2).map fun y => ⟨e,c,π,y⟩

noncomputable def averagedTape (drawProof : PMF (SC i))
    (f : ReceiverMachine.Tape (primitives p B i pub) (SC i) → ℝ) : ℝ :=
  average C0 fun e => average C1 fun c => average drawProof fun π => average C2 fun y => f ⟨e,c,π,y⟩

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem tapeWith_average [Fintype (ReceiverMachine.Tape (primitives p B i pub) (SC i))]
    (drawProof : PMF (SC i)) (f : ReceiverMachine.Tape (primitives p B i pub) (SC i) → ℝ) :
    average (tapeWith p B i pub drawProof) f = averagedTape p B i pub drawProof f := by
  simp only [tapeWith, averagedTape, AdaptiveProof.average_bind, AdaptiveProof.average_map]

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem averagedTape_exact [Fintype (ReceiverMachine.Tape (primitives p B i pub) (SC i))]
    (f : ReceiverMachine.Tape (primitives p B i pub) (SC i) → ℝ) :
    average (tapeLaw p B i pub) f = averagedTape p B i pub (B.proofSystem i pub).simTape f := by
  exact tapeWith_average p B i pub (B.proofSystem i pub).simTape f

variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

theorem virtual_tape_error (s : Cursor D.oracle i (Macro p B i pub))
    (v : EuclideanSpace ℂ (Joint Z A i R)) (unit : ‖v‖ = 1) :
    let score := fun ρ => virtualAccept Z A (macroEndpoint p B D ports i pub)
      (virtualStepper p B D ports i pub ρ) (Instance.publicWord I i {1} pub) s v
    |averagedTape p B i pub (eff.simTape.sampled i pub) score -
      averagedTape p B i pub (B.proofSystem i pub).simTape score| ≤ (simError i : ℝ) := by
  dsimp only
  unfold averagedTape
  apply ProofInterface.average_gap_le
  intro echoes
  apply ProofInterface.average_gap_le
  intro challenge
  let read (proof : SC i) (payload : Real.Branches (P).MessageCoins) :=
    virtualAccept Z A (macroEndpoint p B D ports i pub)
      (virtualStepper p B D ports i pub ⟨echoes,challenge,proof,payload⟩)
      (Instance.publicWord I i {1} pub) s v
  have bounds (proof payload) : 0 ≤ read proof payload ∧ read proof payload ≤ 1 := by
    have b := virtualAccept_bounds Z A (macroEndpoint p B D ports i pub)
      (virtualStepper p B D ports i pub ⟨echoes,challenge,proof,payload⟩)
      (Instance.publicWord I i {1} pub) s v
    simpa only [unit,one_pow] using b
  apply eff.simTape.average_error i pub (fun proof => average C2 (read proof))
  · intro proof
    unfold average
    exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (bounds proof a).1
  · intro proof
    rw [← ProofInterface.average_const C2 1]
    unfold average
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (bounds proof a).2 ENNReal.toReal_nonneg

/-- Shared setup and oracle draws preserve the single proof-tape error. -/
theorem virtual_session_error [Fintype (D.oracle.Table i)]
    (start : ∀ pub : p.Matrix i, D.oracle.Table i → Cursor D.oracle i (Macro p B i pub))
    (v : EuclideanSpace ℂ (Joint Z A i R)) (unit : ‖v‖ = 1) :
    let score (pub : p.Matrix i) (table : D.oracle.Table i)
        (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i)) :=
      virtualAccept Z A (macroEndpoint p B D ports i pub)
        (virtualStepper p B D ports i pub ρ) (Instance.publicWord I i {1} pub) (start pub table) v
    let session (law : p.Matrix i → PMF (SC i)) :=
      average (uniformOfFintype (p.Matrix i)) fun pub => average (D.oracle.sample i) fun table =>
        averagedTape p B i pub (law pub) (score pub table)
    |session (eff.simTape.sampled i) - session (fun pub => (B.proofSystem i pub).simTape)| ≤
      (simError i : ℝ) := by
  dsimp only
  apply ProofInterface.average_gap_le
  intro pub
  apply ProofInterface.average_gap_le
  intro table
  exact virtual_tape_error p B D ports eff i pub Z A (start pub table) v unit
end EchoOT.NativeImplementation.Receiver
