module

public import EchoOT.InteractiveSimulator
public import EchoOT.NativeImplementationReceiverSplitScore
import all EchoOT.NativeImplementationReceiverTapeError
public import EchoOT.NativeReceiverRealScore
public import EchoOT.ReceiverBound
import all EchoOT.InteractiveSimulator
import all EchoOT.NativeImplementationReceiverHistory
import all EchoOT.NativeImplementationReceiverMacro
import all EchoOT.NativeImplementationReceiverNormalize
import all EchoOT.NativeImplementationReceiverTape
import all EchoOT.ReceiverAdaptive
import all EchoOT.NativeReceiverHybrid
import all EchoOT.PackedNativePrefix

/-! The corrupt-receiver arm of the interactive simulator runs the
scheduled ideal ports with its exact proof-tape law. Its remaining proof
loss is the advantage of a specified adaptive proof experiment. -/

public section

namespace EchoOT.Interactive.Receiver

open LocalUC PackedInstance NativeVirtualCoupling NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplayFlatten NativeReceiverHybrid ReceiverSwitch HonestSimulation
open NativeImplementation.Receiver
open Cslib.Probability.PMF
open ProofInterface (average)
open scoped BigOperators Classical
attribute [local instance] Parameters.prime
attribute [local instance] HonestSimulation.Packed.tableFinite

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)

local notation "I" => instanceAt p B D ports

/-- The receiver role receives the public setup and draws its independent
echoes, private encryption coins, and proof simulator tape once. The side
transition uses the live table and the actual ideal functionality state. -/
noncomputable def arm (i : ℕ) [Fintype (SC i)] (pub : p.Matrix i) : Interactive.Arm D.oracle i where
  State := Macro p B i pub
  Tape := ReceiverMachine.Tape (primitives p B i pub) (SC i)
  finite := tapeFinite p B i pub
  draw := tapeLaw p B i pub
  initial _ _ := ({},Ideal.initial _ {1})
  endpoint _ _ := macroEndpoint p B D ports i pub
  side _ tape := virtualStepper p B D ports i pub tape

omit [∀ k, Fintype (Q k)] in
/-- A measured adaptive network request performs precisely the ideal choice,
release and poll and the proof-domain writes of its logical port program.
The equality includes the table seen by the next coherent actor. -/
theorem logicalRequest_ports (i : ℕ) (pub : p.Matrix i) (tape : ReceiverMachine.Tape (primitives p B i pub) (SC i))
    (s : Cursor D.oracle i (Macro p B i pub)) (q : Network.Query (primitives p B i pub))
    (live : ReceiverMachine.Ports.Live D i I pub)
    (shared : live.table = s.table) (ideal : live.endpoint = s.endpoint.2) :
    let prog := ReceiverMachine.netStep (primitives p B i pub) (B.proofSystem i pub) tape (fun _ => false) s.endpoint.1 q
    let ((reply,next),state) := ReceiverMachine.Ports.run D i I pub live prog
    let out := macroNetwork p B D ports i pub tape s q
    (next,state.endpoint) = out.endpoint ∧ state.table = out.table ∧
      out.mail = .reply (true :: ((I).realReply i pub).encode reply) := by
  let prog := ReceiverMachine.netStep (primitives p B i pub) (B.proofSystem i pub) tape (fun _ => false) s.endpoint.1 q
  have h := ReceiverMachine.Ports.run_projects D i I pub live prog
  dsimp only at h ⊢
  generalize ran : ReceiverMachine.Ports.run D i I pub live prog = r at h ⊢
  obtain ⟨⟨reply,next⟩,resume⟩ := r
  dsimp only at h ⊢
  unfold macroNetwork
  erw [← shared,← ideal,← h]
  exact ⟨rfl,((D.tables i).symm_apply_apply _).symm,rfl⟩

omit [∀ k, Fintype (Q k)] in
theorem logicalSender_ports (i : ℕ) (pub : p.Matrix i) (s : Macro p B i pub)
    (cmd : Ideal.Input (primitives p B i pub).Message) :
    (macroEndpoint p B D ports i pub).route s (.honestParty 0 cmd) =
      let step := Ideal.inputStep 0 cmd s.2
      (.party step.1,(s.1,step.2)) := by
  simp only [macroEndpoint,withRoute,senderInput,↓reduceIte,Ideal.sender_no_output]
  rfl

omit [∀ k, Fintype (Q k)] in
/-- The wrapped corrupt actor cannot program the oracle directly. Such
writes occur only through the simulator's private proof program. -/
theorem logicalProgram_denied (i : ℕ) (pub : p.Matrix i)
    (tape : ReceiverMachine.Tape (primitives p B i pub) (SC i))
    (s : Cursor D.oracle i (Macro p B i pub)) (word : Word) :
    let t := macroSide p B D ports i pub tape s (.program word)
    t.table = s.table ∧ t.endpoint = s.endpoint :=
  real_program_denied (macroEndpoint p B D ports i pub) s word rfl

variable (i : ℕ) [Fintype (SC i)] (Z A : Controller D.oracle) {R : Type} [Fintype R]
  (v : World Z A (R := R) i)

noncomputable def idealScore : ℝ :=
  average (uniformOfFintype (p.Matrix i)) fun pub => average (D.oracle.sample i) fun table =>
    let a := arm p B D ports i pub
    average a.draw fun tape =>
      virtualAccept Z A (a.endpoint table tape) (a.side table tape) ((I).publicWord i {1} pub)
        ⟨a.initial table tape,table,.environment,.start,Z.activations.eval i,A.activations.eval i⟩ v

omit [∀ k, Fintype (Q k)] [Fintype (SC i)] in
set_option backward.isDefEq.respectTransparency false in
theorem simulator_receiver_score [∀ k, Fintype (SC k)]
    (honest sender : (k : ℕ) → (I).Public k → Interactive.Arm D.oracle k) :
    let _ : Fintype ((I).Public i) := (inferInstance : Fintype (p.Matrix i))
    ((Interactive.Simulator.ofArms (I) honest sender (fun k pub => arm p B D ports k (show p.Matrix k from pub))).score i .receiver Z A v) =
      idealScore p B D ports i Z A v := by
  unfold Interactive.Simulator.score Interactive.Simulator.atTable Interactive.Simulator.ofArms idealScore
  rw [setup_law]
  simp only [arm,Corruption.parties,NativeVirtualPrelude.identity_eq]
  rfl

variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z A i W) (j : ℕ)
  (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)
  (unit : ‖v‖ = 1)

local notation "preFor" => pre p B D ports i fits Z A room j v unit
local notation "firstFor" => first (R := R) p B D ports i fits Z A room j
local notation "replayFor" => replayAt (R := R) p B D ports i fits Z A room j
local notation "noFlight" => noProof (R := R) p B D ports i fits Z A room j
local notation "scale" => PackedRegev.scale (p.q i) (p.packing i)
local notation "cap" => NativeReceiverTwoKey.layers p D i Z A j
local notation "Witness" => PackedWitness (p.rows i) (p.challenge i) (p.packing i)

include zc ac in
/-- All traces are kept, including an early or a late offer, abort, and
a trace that never delivers a first address or a valid echo. -/
theorem split_eq_idealScore (δ : ℚ) :
    acceptScore (B.proofSystem i) preFor firstFor replayFor noFlight scale δ .split =
      idealScore p B D ports i Z A v := by
  rw [split_score_virtual p B D ports i fits Z A room j zc ac v unit δ]
  unfold idealScore arm initialVirtual
  rfl

variable [∀ k, Fintype (PC k)]

/-- The exact adaptive primitive test, including both coherent oracle
domains, the measured prefix and the retained quantum continuation. -/
noncomputable def proofTest (pub : p.Matrix i) (w : Witness) :=
  adaptiveTest (preFor pub) (firstFor pub) (replayFor pub) (noFlight pub) pub scale w

noncomputable def genuineProofScore (pub : p.Matrix i) (w : Witness) : ℝ :=
  AdaptiveProof.game (proofTest p B D ports i Z A v fits room j unit pub w)
    (B.proofSystem i pub).proverTape (B.proofSystem i pub).prove

noncomputable def simulatedProofScore (pub : p.Matrix i) (w : Witness) : ℝ :=
  AdaptiveProof.game (proofTest p B D ports i Z A v fits room j unit pub w)
    (B.proofSystem i pub).simTape (fun statement _ => (B.proofSystem i pub).simulate statement)

/-- First draw the genuine public matrix and the independent witness coins.
Both experiments then run the same adaptive observation rule pointwise. -/
noncomputable def proofAdvantage : ℝ :=
  |(𝔼 pub : p.Matrix i, average (uniformOfFintype Witness) fun w =>
      genuineProofScore p B D ports i Z A v fits room j unit pub w) -
    (𝔼 pub : p.Matrix i, average (uniformOfFintype Witness) fun w =>
      simulatedProofScore p B D ports i Z A v fits room j unit pub w)|

theorem proofAdvantage_le {ε : ℝ}
    (pointwise : ∀ pub w,
      |genuineProofScore p B D ports i Z A v fits room j unit pub w -
        simulatedProofScore p B D ports i Z A v fits room j unit pub w| ≤ ε) :
    proofAdvantage p B D ports i Z A v fits room j unit ≤ ε := by
  unfold proofAdvantage
  rw [← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro pub _
  exact ProofInterface.average_gap_le _ (pointwise pub)

omit [∀ k, Fintype (PC k)] in
theorem simulatedProof_common (pub : p.Matrix i) (δ : ℚ) :
    average (uniformOfFintype Witness) (simulatedProofScore p B D ports i Z A v fits room j unit pub) =
      𝔼 H : ProofInterface.Tables (p.Keys i) (Q i) (V i),
        firstScore (B.proofSystem i pub) (preFor pub) (firstFor pub) (replayFor pub) (noFlight pub)
          pub scale H δ .common := by
  unfold simulatedProofScore AdaptiveProof.game proofTest
  simp only [← AdaptiveProof.average_uniform]
  rw [AdaptiveProof.average_comm]
  apply congrArg (ProofInterface.average (uniformOfFintype (ProofInterface.Tables (p.Keys i) (Q i) (V i))))
  funext H
  exact staged_simulated_eq (preFor pub) (firstFor pub) (replayFor pub) (noFlight pub) pub scale (B.proofSystem i pub) H δ

include zc ac in
theorem real_common_gap_eq (δ : ℚ) :
    |(I).realAccept i {1} Z A v - acceptScore (B.proofSystem i) preFor firstFor replayFor noFlight scale δ .common| =
      proofAdvantage p B D ports i Z A v fits room j unit := by
  rw [NativeReceiverGenuine.real_to_honest p B D ports i fits Z A room j zc ac v unit]
  unfold proofAdvantage honestScore acceptScore honestReplay genuineProofScore proofTest
  simp_rw [← simulatedProof_common p B D ports i Z A v fits room j unit _ δ]

include zc ac in
/-- The actual corrupt-receiver execution and the interactive ideal arm
differ by the explicit proof experiment, the measured bad-key event,
and the ciphertext comparison loss. No native test admission is used. -/
theorem case_bound (security : ℕ)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i) :
    |(I).realAccept i {1} Z A v - idealScore p B D ports i Z A v| ≤
      proofAdvantage p B D ports i Z A v fits room j unit +
        (2 * (cap : ℝ) + 1)^4 / 2^(4*security+2) +
        switchCost (p.challenge i) (p.message i) (p.packing i) ((2 : ℚ)^security)⁻¹ := by
  let δ := ((2 : ℚ)^security)⁻¹
  let middle := acceptScore (B.proofSystem i) preFor firstFor replayFor noFlight scale δ .common
  let split := acceptScore (B.proofSystem i) preFor firstFor replayFor noFlight scale δ .split
  have gap := real_common_gap_eq p B D ports i Z A v fits room j zc ac unit δ
  have switch := acceptScore_gap (B.proofSystem i) preFor firstFor replayFor noFlight scale δ (by positivity)
  have budget (pub : p.Matrix i) : MeasuredQueries.queries (preFor pub).schedule ≤ cap := by
    unfold NativeReceiverHybrid.pre
    rw [PackedNativePrefix.queries]
  have search := ReceiverBound.jointBad_of_density preFor firstFor δ cap
    (KeyDensity.mean_badDensity_le_sq security dimension) budget
  rw [mul_one_div] at search
  rw [← split_eq_idealScore p B D ports i Z A v fits room j zc ac unit δ]
  refine (abs_sub_le _ middle split).trans ?_
  rw [gap]
  exact (add_le_add (le_refl _) (switch.trans (add_le_add search (le_refl _)))).trans
    (le_of_eq (add_assoc _ _ _).symm)

/-- The replay dimensions can be chosen from the actual two actors.
No assertion that the proof test belongs to any efficient class is needed. -/
theorem cap_free_case (security : ℕ)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i) :
    ∃ (W j : ℕ) (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W) (room : Room Z A i W),
      |(I).realAccept i {1} Z A v - idealScore p B D ports i Z A v| ≤
        proofAdvantage p B D ports i Z A v fits room j unit +
          (2 * (NativeReceiverTwoKey.layers p D i Z A j : ℝ) + 1)^4 / 2^(4*security+2) +
          switchCost (p.challenge i) (p.message i) (p.packing i) ((2 : ℚ)^security)⁻¹ := by
  obtain ⟨Ws,Js,_,_,available⟩ := exists_global_caps Z A
  obtain ⟨⟨fits,room⟩,zc,ac⟩ := available i
  exact ⟨Ws i, Js i, fits,room,case_bound p B D ports i Z A v fits room (Js i) zc ac unit security dimension⟩

end EchoOT.Interactive.Receiver
