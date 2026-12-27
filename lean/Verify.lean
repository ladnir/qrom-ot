import Checks
import Lean

/-! Audit every imported OT and CSLib declaration, including private
and generated declarations. Fail the build on any other axiom. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ot := 0
  let mut cs := 0
  let mut total := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isOT := (`QromOT).isPrefixOf mod
    if isOT || (`CslibFrontier).isPrefixOf mod then
      if isOT then ot := ot + 1 else cs := cs + 1
      for name in data.constNames do
        for a in ← Lean.collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {name}"
        total := total + 1
  unless ot > 0 && cs > 0 do throwError "Expected both OT and CSLib imports"
  IO.println s!"PASS {ot} OT and {cs} CSLib modules, {total} declarations"

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOT.Global QromOT.BatchOT.FS.Growing

#check @RegevInstance.gaussian_global_ot
#check @QromOT.regev_realizes_ot
#check @QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot
#check @QromOT.regev_realizes_four_way_ot
#check @QromOT.regev_realizes_four_way_ot_real
#print axioms RegevInstance.gaussian_global_ot
#print axioms QromOT.regev_realizes_ot
#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot
#print axioms QromOT.regev_realizes_four_way_ot
#print axioms QromOT.regev_realizes_four_way_ot_real
#print axioms Regev.sampled_of_gaussian_lwe
#print axioms RegevRate.rates
#print axioms RegevInstance.publicWords
#print axioms RegevSampleAssembly.matrixLaw
#print axioms CertifiedStrictDefault.ledger
#print axioms CertifiedProfile.joint_budget

-- Instantiate the generic namespace as well. The width is fixed per deployment.
section
local instance (w : ℕ) : Session (BitString w) where
  wire := BitCode.bits w

#check fun (w : ℕ) (sid : BitString w)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) =>
    QromOT.regev_realizes_ot sid hard

#check fun (w : ℕ) (sid : BitString w)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) =>
    QromOT.regev_realizes_four_way_ot sid hard
end

-- Grouped reductions on the authenticated global oracle
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.global_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.binary_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.four_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.Decoding.decoding_bound

-- The grouped binary instance recovers the original correction estimate.
example (d : ℕ) : QromOT.BatchOT.Grouped.Walsh.correctionLoss Unit d =
    1 / (2 * Real.sqrt (2 ^ d)) := by
  simp only [QromOT.BatchOT.Grouped.Walsh.correctionLoss,
    QromOT.BatchOT.Grouped.Walsh.order,Fintype.card_unit,show (1:ℕ) ≠ 2 by decide,
    show (1:ℕ) ≠ 3 by decide, ↓reduceIte,
    Real.inv_rpow (by positivity : (0:ℝ) ≤ 2^d),← Real.sqrt_eq_rpow]
  simp [div_eq_mul_inv,mul_comm]

#check @QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction
-- Fourier correction, rank and finite Fiat–Shamir counts
#print axioms QromOT.BatchOT.Grouped.Walsh.dual_rank
#print axioms QromOT.BatchOT.Grouped.Walsh.passing_bound
#print axioms QromOT.BatchOT.Grouped.Walsh.four_loss
#print axioms QromOT.BatchOT.Grouped.FieldOutput.row
#print axioms QromOT.BatchOT.Grouped.FieldOutput.output128
#print axioms QromOT.BatchOT.Grouped.FieldOutput.output256
#print axioms QromOT.BatchOT.Grouped.Shape.Benchmark.rate
#print axioms QromOT.BatchOT.Grouped.Shape.Benchmark.query_cap
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender_at_cap
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction

-- Four-way encryption and the actual Gaussian decision-LWE word tests
open QromOT.BatchOT.Grouped.Lattice in
#check @gaussian_execution
#print axioms QromOT.BatchOT.Grouped.Lattice.rowBound
#print axioms QromOT.BatchOT.Grouped.Lattice.both_tails
#print axioms QromOT.BatchOT.Grouped.Lattice.decoding
#print axioms QromOT.BatchOT.Grouped.Lattice.column_bound
#print axioms QromOT.BatchOT.Grouped.Lattice.context_polynomial
#print axioms QromOT.BatchOT.Grouped.Lattice.charge_negligible
#print axioms QromOT.BatchOT.Grouped.Lattice.residual_small
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_reduction
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_execution

-- Existence check for the generic oracle encoding. Rank is used only
-- in this check and carries no claim about circuit cost.
open QromOT.BatchOT.Grouped.Lattice in
example (k : ℕ) (Sid : Type) [Fintype Sid] : Nonempty ((shape k).Encoding Sid) :=
  ⟨QromOT.BatchOT.Grouped.Shape.Encoding.finite (shape k) Sid⟩

-- Seed delivery and mask identities, independent of the choice of encryption.
#print axioms QromOT.BatchOT.Grouped.MarginalCoupling.exists_coordinate_coupling
#print axioms QromOT.BatchOT.Grouped.MarginalCoupling.exists_marginals
#print axioms QromOT.BatchOT.Grouped.MarginalCoupling.exists_uniform_marginals
#print axioms QromOT.BatchOT.Grouped.MaskTranslation.honestEquiv
#print axioms QromOT.BatchOT.Grouped.MaskTranslation.middle
#print axioms QromOT.BatchOT.Grouped.WeightedQuery.mean_square
#print axioms QromOT.BatchOT.Grouped.FreshPad.marginal
#print axioms QromOT.BatchOT.Grouped.GroupLaw.detach
#print axioms QromOT.BatchOT.Grouped.MaskBridge.switch_difference
#print axioms QromOT.BatchOT.Grouped.FreshSalt.refresh
#print axioms QromOT.BatchOT.Grouped.FreshExperiment.compare
#print axioms QromOT.BatchOT.Grouped.SaltedMasks.comparison
#print axioms QromOT.BatchOT.Grouped.TailMoment.hidden
#print axioms QromOT.BatchOT.Grouped.Eight.layout
#print axioms QromOT.BatchOT.Grouped.Eight.splitTail
#print axioms QromOT.BatchOT.Grouped.Eight.recover_label
#print axioms QromOT.BatchOT.Grouped.Eight.Fallback.trials_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Fallback.probability
#print axioms QromOT.BatchOT.Grouped.Eight.Fallback.failure
#print axioms QromOT.BatchOT.Grouped.Walsh.eight_mass
#print axioms QromOT.BatchOT.Grouped.Shape.EightCounts.rate
#print axioms QromOT.BatchOT.Grouped.Shape.EightCounts.suffix
#print axioms QromOT.BatchOT.Grouped.Eight.answer_eq
#print axioms QromOT.BatchOT.Grouped.Eight.respond_eq
#print axioms QromOT.BatchOT.Grouped.Eight.bound
#print axioms QromOT.BatchOT.Grouped.TailMoment.rounded
#print axioms QromOT.BatchOT.Grouped.Eight.coordinate
#print axioms QromOT.BatchOT.Grouped.Eight.Tape.collision
#print axioms QromOT.BatchOT.Grouped.Eight.pairAverage
#print axioms QromOT.BatchOT.Grouped.Eight.marginal_square
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.balanced
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.rare
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.on_collision
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.law
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.resample
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.one_head
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.batch
#print axioms QromOT.BatchOT.Grouped.Eight.Ring.adaptive
#print axioms QromOT.BatchOT.Grouped.Eight.Protocol.selected_key
#print axioms QromOT.BatchOT.Grouped.Eight.Protocol.labels_eq
#print axioms QromOT.BatchOT.Grouped.Eight.Protocol.extract
#print axioms QromOT.BatchOT.Grouped.Eight.Protocol.run_correct

-- Eight-way authenticated execution and programming
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Trace.bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.saved_immutable
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.load_all
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.real_exec
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.ideal_exec
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Both.exactExecution
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest.honest_reduction
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Split.extracts
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Split.extract_ideal
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_reduction
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.programmed_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_bound

#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.same_branches
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.check_entry
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.payload_entry
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_hybrids
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.exact_swap
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.erase
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.fixed_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.receiver_mask_only
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.middle
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.receiver_pad_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.splice
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.residual
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.of_suffix
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.gap_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.odd_size
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_of_suffix
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.route_score
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.at_packet
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.view_local
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.worst_square
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.packet_tail
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_fair
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame.sender_switch
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame.passive_switch
#print axioms QromOT.BatchOT.Grouped.Eight.Lattice.law
#print axioms QromOT.BatchOT.Grouped.Eight.Lattice.seven
#print axioms QromOT.BatchOT.Grouped.Eight.Lattice.sender_mlwe
#print axioms QromOT.BatchOT.Grouped.Eight.Lattice.honest_mlwe
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.separated
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.radius
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.reduction
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding.marginal
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding.fair
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.decoder_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.offer_correct_or_small
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.continue_ideal
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.continue_real
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.write_loss
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.trial_check
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.checked
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.suffix
#print axioms QromOT.BatchOT.Grouped.Eight.Lattice.sender_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Schedule.Parameters.checkSpec
#print axioms QromOT.BatchOT.Grouped.Eight.Schedule.Parameters.outputSpec
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.rankEncoding
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.remove_choice
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.both_halves
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.detach
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.middle
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.charge_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.public_gap
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.both_honest
#print axioms QromOT.BatchOT.Grouped.Eight.Suite.Encoding.global_reduction
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_ot
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_128
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_256
#print axioms QromOT.BatchOT.Grouped.Eight.Pivot.pivot_fraction
#print axioms QromOT.BatchOT.Grouped.Eight.Pivot.gap_eq
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_shared
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.dominate
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.cancel
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.unwrap
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.noise_bound
#print axioms QromOT.BatchOT.Grouped.Eight.Rate.sender
#print axioms QromOT.BatchOT.Grouped.Eight.Rate.receiver
#print axioms QromOT.BatchOT.Grouped.Eight.Rate.honest
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_concrete
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.packing
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.spectrum
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.arithmetic
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.numerical_corollary
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.Moment.support_bound
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.Moment.bucket_bound
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.Moment.Calc.certified
#print axioms QromOT.BatchOT.Grouped.Eight.BCH.decoder_rate
#check @QromOT.BatchOT.Grouped.Eight.one_head_bound
#print axioms QromOT.BatchOT.Grouped.Eight.one_head_bound

-- Concrete reductions
#print axioms QromOT.BatchOT.FS.Final.fourRound_reference_reduction
#print axioms QromOT.BatchOT.FS.Final.fourRound_compact_reduction

-- Interactive reductions
#print axioms QromOT.BatchOTq.Final.batchOT_realizes_batch169_compact_mlwe
#print axioms QromOT.BatchOTq.Final.Batch169.receiver169_compact_le
#print axioms QromOT.BatchOTq.Final.Batch169.sender169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.passive169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.both169_compact_eq_zero
