module

public import EchoOT.HonestSimulationDecisionReads
public import EchoOT.NativeReplayScheduler
import all EchoOT.LocalUC
import all EchoOT.NativeReplaySignature
import all EchoOT.HonestSimulationPacked

/-!
# The two native phases of the honest LWE test

The trusted read block outputs the cached packet data. The read-only cursor
then executes the real environment and adversary controllers on the
unchanged oracle, with the same auxiliary state and clocks.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC NativeReplay NativeReplayScheduler NativeReplaySharedActivation
open NativeReplaySignature NativeReplayActors NativeReplayTimeline

variable {O : Oracle} {n W : ℕ} {R : Type} [Fintype R]
variable (I : Instance O) (pub : I.Public n)
variable (k a : I.K n) (tape : Real.SenderTape (I.primitives n pub))
  (default : (I.primitives n pub).Message)
variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z Adv : Controller O)
variable (room : Room Z Adv n W)

@[expose] def startCursor : Snapshot (Replay (I.primitives n pub).Message) :=
  {endpoint := .waiting none, envLeft := Z.activations.eval n, sideLeft := Adv.activations.eval n}

@[expose] noncomputable def runCached (cache : Cache (I.primitives n pub)) :
    Timeline fits (Ref W R) (Result (Replay (I.primitives n pub).Message)) :=
  let initial := startCursor I pub Z Adv
  run (cachedEndpoint I pub cache k a tape default) fits Z Adv (I.publicWord n ∅ pub) room
    (fun _ _ => false) (initial.rank + 1) initial

theorem runCached_within (cache : Cache (I.primitives n pub)) (stepCap : ℕ)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit n (Z.read n w)).instructions.length ≤ stepCap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit n (Adv.read n w)).instructions.length ≤ stepCap) :
    (runCached (R := R) I pub k a tape default fits Z Adv room cache).within
      (horizon (startCursor I pub Z Adv) stepCap) :=
  run_within (cachedEndpoint I pub cache k a tape default) fits Z Adv (I.publicWord n ∅ pub) room
    (fun _ _ => false) _ _ _ zCap aCap

/-- The second phase uses the actual native timeline, following the main
runner exactly even after a session output or a withheld packet. -/
theorem runCached_evaluate (H : O.Table n) (v : World Z Adv (R := R) n) :
    let _ := I.group n
    let Q := I.routines n pub
    let cache := (preprocess Q k a tape).run H
    (runCached I pub k a tape default fits Z Adv room cache).evaluate (sessionTable O n H)
      (fun b ψ => if b.accepted then ‖ψ‖ ^ 2 else 0)
      (environmentMemory fits Z Adv room.zMemory room.aMemory v) =
    accept Z Adv (packetEndpoint I n pub H (realTape Q k a tape H default)) (I.publicWord n ∅ pub)
      ((startCursor I pub Z Adv).restore H) v := by
  dsimp only
  let _ := I.group n
  let Q := I.routines n pub
  let cache := (preprocess Q k a tape).run H
  unfold runCached
  rw [evaluate_accept (cachedEndpoint I pub cache k a tape default) fits Z Adv
    (I.publicWord n ∅ pub) room H rfl]
  rw [cachedEndpoint_eq I pub k a tape default H]
  rfl

section Combined

variable (scratch : O.Address n) (decode : ∀ a : O.Address n, BitVec (O.answerWidth n) → O.Value n a)

abbrev ActorRegisters := MeasuredQueries.Basis (O.Address n) (O.answerWidth n)
  (CommonWork O n fits (Ref W R))

@[expose] noncomputable def prelude :
    ReadScript O n (O.answerWidth n) (ActorRegisters (R := R) fits) (Cache (I.primitives n pub)) :=
  let _ := I.group n
  lowerRead scratch decode (preprocess (I.routines n pub) k a tape)

theorem prelude_within (cap : ℕ) :
    let _ := I.group n
    let Q := I.routines n pub
    (∀ a keys c, readWithin (Q.prove a keys c tape.challenge tape.challengeCoins tape.proofCoins) cap) →
      (prelude (R := R) I pub k a tape fits scratch decode).within (4 * (2 + 2*cap)) := by
  intro _ Q proof
  exact lowerRead_within scratch decode _ _ (preprocess_within Q k a tape cap proof)

@[expose] noncomputable def glueScore (H : O.Table n) (v : World Z Adv (R := R) n) : ℝ :=
  let u := environmentMemory fits Z Adv room.zMemory room.aMemory v
  let T := sessionTable O n H
  (prelude (R := R) I pub k a tape fits scratch decode).evaluate T (fun cache branch =>
    (runCached I pub k a tape default fits Z Adv room cache).evaluate T
      (fun result ψ => if result.accepted then ‖ψ‖ ^ 2 else 0)
      (ClassicalPort.residual (scratch,0#(O.answerWidth n)) branch))
    (attachToken (scratch,0#(O.answerWidth n)) u)

theorem glueScore_exact (H : O.Table n) (v : World Z Adv (R := R) n)
    (faithful : ∀ a, decode a (sessionTable O n H a) = H a) :
    let _ := I.group n
    let Q := I.routines n pub
    glueScore I pub k a tape default fits Z Adv room scratch decode H v =
      accept Z Adv (packetEndpoint I n pub H (realTape Q k a tape H default)) (I.publicWord n ∅ pub)
        ((startCursor I pub Z Adv).restore H) v := by
  intro _ Q
  let u := environmentMemory fits Z Adv room.zMemory room.aMemory v
  let T := sessionTable O n H
  let test (result : Result (Replay (I.primitives n pub).Message))
      (p : NativeReplaySharedActivation.Space fits (Ref W R)) : ℝ :=
    if result.accepted then ‖p‖ ^ 2 else 0
  let score (cache : Cache (I.primitives n pub))
      (branch : Space O n (O.answerWidth n) (ActorRegisters (R := R) fits)) :=
    (runCached I pub k a tape default fits Z Adv room cache).evaluate T test
      (ClassicalPort.residual (scratch,0#(O.answerWidth n)) branch)
  have zero (c : Cache (I.primitives n pub)) : score c 0 = 0 := by
    unfold score
    rw [map_zero, script_zero]
    intro result
    by_cases b : result.accepted <;> simp [test, b]
  change (lowerRead scratch decode (preprocess Q k a tape)).evaluate T score
    (attachToken (scratch,0#(O.answerWidth n)) u) = _
  rw [lowerRead_evaluate scratch decode H T faithful _ score zero u]
  have retained : ClassicalPort.residual (scratch,0#(O.answerWidth n))
      (attachToken (scratch,0#(O.answerWidth n)) u) = u := by
    ext x
    simp [attachToken]
  unfold score
  rw [retained]
  exact runCached_evaluate I pub k a tape default fits Z Adv room H v

end Combined


namespace Packed

open PackedInstance SenderLWE
open Cslib.Probability.PMF
open scoped Classical BigOperators NNReal

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
attribute [local instance] Parameters.prime
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ)
variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (ψ : World Z Adv (R := R) i)
variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z Adv i W)
variable (scratch : D.oracle.Address i)
variable (decode : ∀ a : D.oracle.Address i, BitVec (D.oracle.answerWidth i) → D.oracle.Value i a)

local notation "PInst" => instanceAt p B D ports

/-- The generic proof action budget charges both possibilities for the later
honest orientation. The staged observer has no other trusted oracle loads. -/
theorem prelude_within_of_prove_bound (A : p.Matrix i) (k a : p.Keys i)
    (σ : Real.SenderTape (primitives p B i A)) (cap : ℕ)
    (bound : ∀ statement witness, ((B.proofSystem i A).prove statement witness σ.proofCoins).within cap) :
    (prelude (R := R) PInst A k a σ fits scratch decode).within (4 * (2 + 2*cap)) := by
  apply prelude_within
  intro t keys c
  exact readProgram_within D i _ (bound (t,keys,c) (σ.challenge,σ.challengeCoins))

theorem glueScore_fromTarget (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) (k a : p.Keys i)
    (faithful : ∀ x, decode x (sessionTable D.oracle i H x) = H x) :
    glueScore PInst A k a σ (fun _ => false) fits Z Adv room scratch decode H ψ =
      HonestSimulation.Packed.fromTarget p B D ports i Z Adv ψ A H σ k a := by
  rw [glueScore_exact PInst A k a σ (fun _ => false) fits Z Adv room scratch decode H ψ faithful]
  rfl

variable [∀ i, Fintype (PC i)]

/-- The staged test, with the exact joint oracle and honest-tape laws of the
packed reduction. The table parameter belongs to evaluation; the generated
read script and cursor only make calls through its live XOR oracle. -/
@[expose] noncomputable def glueReduction
    (c : Challenge (p.q i) (p.rows i) (p.dim i)) : ℝ :=
  let _ := HonestSimulation.Packed.tableFinite p D i
  let (A,k) := c
  ProofInterface.average (D.oracle.sample i) fun H =>
    let _ := HonestSimulation.Packed.finiteSender p B i A
    ProofInterface.average (senderTape p B i A).eval fun σ =>
      (Finset.expect Finset.univ (fun a : p.Keys i =>
        glueScore PInst A k a σ (fun _ => false) fits Z Adv room scratch decode H ψ) : ℝ)

theorem glueReduction_eq
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y) :
    glueReduction p B D ports i Z Adv ψ fits room scratch decode =
      HonestSimulation.Packed.reduction p B D ports i Z Adv ψ := by
  funext c
  rcases c with ⟨A,k⟩
  unfold glueReduction HonestSimulation.Packed.reduction
  have faithfulTable (H : D.oracle.Table i) (x : D.oracle.Address i) :
      decode x (sessionTable D.oracle i H x) = H x := by
    unfold sessionTable
    exact faithful x (H x)
  simp only [glueScore_fromTarget p B D ports i Z Adv ψ fits room scratch decode A _ _ k _
    (faithfulTable _)]

end Packed

end EchoOT.HonestSimulation.Decision
