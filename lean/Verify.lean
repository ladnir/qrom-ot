import Checks
import Lean

/-! Audit every imported OT and CSLib declaration, including private
and generated declarations. Fail the build on any other axiom. -/
open Lean
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOT.Global QromOT.BatchOT.FS.Growing

#check @RegevInstance.gaussian_global_ot
#check @QromOT.regev_realizes_ot
#check @QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot
#check @QromOT.regev_realizes_four_way_ot
#check @QromOT.regev_realizes_four_way_ot_real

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

-- The grouped binary instance recovers the original correction estimate.
example (d : ℕ) : QromOT.BatchOT.Grouped.Walsh.correctionLoss Unit d =
    1 / (2 * Real.sqrt (2 ^ d)) := by
  simp only [QromOT.BatchOT.Grouped.Walsh.correctionLoss,
    QromOT.BatchOT.Grouped.Walsh.order,Fintype.card_unit,show (1:ℕ) ≠ 2 by decide,
    show (1:ℕ) ≠ 3 by decide, ↓reduceIte,
    Real.inv_rpow (by positivity : (0:ℝ) ≤ 2^d),← Real.sqrt_eq_rpow]
  simp [div_eq_mul_inv,mul_comm]

#check @QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction

open QromOT.BatchOT.Grouped.Lattice in
#check @gaussian_execution

-- Existence check for the generic oracle encoding. Rank is used only
-- in this check and carries no claim about circuit cost.
open QromOT.BatchOT.Grouped.Lattice in
example (k : ℕ) (Sid : Type) [Fintype Sid] : Nonempty ((shape k).Encoding Sid) :=
  ⟨QromOT.BatchOT.Grouped.Shape.Encoding.finite (shape k) Sid⟩

#check @QromOT.BatchOT.Grouped.Eight.one_head_bound

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ot := 0
  let mut cs := 0
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isOT := (`QromOT).isPrefixOf mod
    if isOT || (`CslibFrontier).isPrefixOf mod then
      if isOT then ot := ot + 1 else cs := cs + 1
      for name in data.constNames do
        names := names.push name
  unless ot > 0 && cs > 0 do throwError "Expected both OT and CSLib imports"
  let reports : Array Name := #[
    ``RegevInstance.gaussian_global_ot,
    ``QromOT.regev_realizes_ot,
    ``QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot,
    ``QromOT.regev_realizes_four_way_ot,
    ``QromOT.regev_realizes_four_way_ot_real,
    ``Regev.sampled_of_gaussian_lwe,
    ``RegevRate.rates,
    ``RegevInstance.publicWords,
    ``RegevSampleAssembly.matrixLaw,
    ``CertifiedStrictDefault.ledger,
    ``CertifiedProfile.joint_budget,
    -- Grouped reductions on the authenticated global oracle
    ``QromOT.BatchOT.Grouped.Shape.Encoding.global_reduction,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.binary_reduction,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.four_reduction,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.Decoding.decoding_bound,
    -- Fourier correction, rank and finite Fiat–Shamir counts
    ``QromOT.BatchOT.Grouped.Walsh.dual_rank,
    ``QromOT.BatchOT.Grouped.Walsh.passing_bound,
    ``QromOT.BatchOT.Grouped.Walsh.four_loss,
    ``QromOT.BatchOT.Grouped.FieldOutput.row,
    ``QromOT.BatchOT.Grouped.FieldOutput.output128,
    ``QromOT.BatchOT.Grouped.FieldOutput.output256,
    ``QromOT.BatchOT.Grouped.Shape.Benchmark.rate,
    ``QromOT.BatchOT.Grouped.Shape.Benchmark.query_cap,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender_at_cap,
    ``QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction,
    -- Four-way encryption and the actual Gaussian decision-LWE word tests
    ``QromOT.BatchOT.Grouped.Lattice.rowBound,
    ``QromOT.BatchOT.Grouped.Lattice.both_tails,
    ``QromOT.BatchOT.Grouped.Lattice.decoding,
    ``QromOT.BatchOT.Grouped.Lattice.column_bound,
    ``QromOT.BatchOT.Grouped.Lattice.context_polynomial,
    ``QromOT.BatchOT.Grouped.Lattice.charge_negligible,
    ``QromOT.BatchOT.Grouped.Lattice.residual_small,
    ``QromOT.BatchOT.Grouped.Lattice.gaussian_reduction,
    ``QromOT.BatchOT.Grouped.Lattice.gaussian_execution,
    -- Seed delivery and mask identities, independent of the choice of encryption.
    ``QromOT.BatchOT.Grouped.MarginalCoupling.exists_coordinate_coupling,
    ``QromOT.BatchOT.Grouped.MarginalCoupling.exists_marginals,
    ``QromOT.BatchOT.Grouped.MarginalCoupling.exists_uniform_marginals,
    ``QromOT.BatchOT.Grouped.MaskTranslation.honestEquiv,
    ``QromOT.BatchOT.Grouped.MaskTranslation.middle,
    ``QromOT.BatchOT.Grouped.WeightedQuery.mean_square,
    ``QromOT.BatchOT.Grouped.FreshPad.marginal,
    ``QromOT.BatchOT.Grouped.GroupLaw.detach,
    ``QromOT.BatchOT.Grouped.MaskBridge.switch_difference,
    ``QromOT.BatchOT.Grouped.FreshSalt.refresh,
    ``QromOT.BatchOT.Grouped.FreshExperiment.compare,
    ``QromOT.BatchOT.Grouped.SaltedMasks.comparison,
    ``QromOT.BatchOT.Grouped.TailMoment.hidden,
    ``QromOT.BatchOT.Grouped.Eight.layout,
    ``QromOT.BatchOT.Grouped.Eight.splitTail,
    ``QromOT.BatchOT.Grouped.Eight.recover_label,
    ``QromOT.BatchOT.Grouped.Eight.Fallback.trials_bound,
    ``QromOT.BatchOT.Grouped.Eight.Fallback.probability,
    ``QromOT.BatchOT.Grouped.Eight.Fallback.failure,
    ``QromOT.BatchOT.Grouped.Walsh.eight_mass,
    ``QromOT.BatchOT.Grouped.Shape.EightCounts.rate,
    ``QromOT.BatchOT.Grouped.Shape.EightCounts.suffix,
    ``QromOT.BatchOT.Grouped.Eight.answer_eq,
    ``QromOT.BatchOT.Grouped.Eight.respond_eq,
    ``QromOT.BatchOT.Grouped.Eight.bound,
    ``QromOT.BatchOT.Grouped.TailMoment.rounded,
    ``QromOT.BatchOT.Grouped.Eight.coordinate,
    ``QromOT.BatchOT.Grouped.Eight.Tape.collision,
    ``QromOT.BatchOT.Grouped.Eight.pairAverage,
    ``QromOT.BatchOT.Grouped.Eight.marginal_square,
    ``QromOT.BatchOT.Grouped.Eight.Ring.balanced,
    ``QromOT.BatchOT.Grouped.Eight.Ring.rare,
    ``QromOT.BatchOT.Grouped.Eight.Ring.on_collision,
    ``QromOT.BatchOT.Grouped.Eight.Ring.law,
    ``QromOT.BatchOT.Grouped.Eight.Ring.resample,
    ``QromOT.BatchOT.Grouped.Eight.Ring.one_head,
    ``QromOT.BatchOT.Grouped.Eight.Ring.batch,
    ``QromOT.BatchOT.Grouped.Eight.Ring.adaptive,
    ``QromOT.BatchOT.Grouped.Eight.Protocol.selected_key,
    ``QromOT.BatchOT.Grouped.Eight.Protocol.labels_eq,
    ``QromOT.BatchOT.Grouped.Eight.Protocol.extract,
    ``QromOT.BatchOT.Grouped.Eight.Protocol.run_correct,
    -- Eight-way authenticated execution and programming
    ``QromOT.BatchOT.Grouped.Eight.Suite.Trace.bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.saved_immutable,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.load_all,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.real_exec,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.ideal_exec,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Both.exactExecution,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest.honest_reduction,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Split.extracts,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Split.extract_ideal,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_reduction,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.programmed_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.same_branches,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.check_entry,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.payload_entry,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.receiver_hybrids,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.exact_swap,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.erase,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.fixed_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots.receiver_mask_only,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.middle,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.receiver_pad_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.splice,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.residual,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.of_suffix,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.gap_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.odd_size,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_of_suffix,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.route_score,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.at_packet,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.view_local,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.worst_square,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.packet_tail,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame.Stop.receiver_fair,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame.sender_switch,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame.passive_switch,
    ``QromOT.BatchOT.Grouped.Eight.Lattice.law,
    ``QromOT.BatchOT.Grouped.Eight.Lattice.seven,
    ``QromOT.BatchOT.Grouped.Eight.Lattice.sender_mlwe,
    ``QromOT.BatchOT.Grouped.Eight.Lattice.honest_mlwe,
    ``QromOT.BatchOT.Grouped.Eight.BCH.separated,
    ``QromOT.BatchOT.Grouped.Eight.BCH.radius,
    ``QromOT.BatchOT.Grouped.Eight.BCH.reduction,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding.marginal,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding.fair,
    ``QromOT.BatchOT.Grouped.Eight.BCH.decoder_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.offer_correct_or_small,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.continue_ideal,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.continue_real,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.write_loss,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Checkpoint.trial_check,
    ``QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.checked,
    ``QromOT.BatchOT.Grouped.Eight.Suite.SenderGame.suffix,
    ``QromOT.BatchOT.Grouped.Eight.Lattice.sender_bound,
    ``QromOT.BatchOT.Grouped.Eight.Schedule.Parameters.checkSpec,
    ``QromOT.BatchOT.Grouped.Eight.Schedule.Parameters.outputSpec,
    ``QromOT.BatchOT.Grouped.Eight.Suite.rankEncoding,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.remove_choice,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.both_halves,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.detach,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.middle,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.charge_bound,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.PublicRun.public_gap,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.both_honest,
    ``QromOT.BatchOT.Grouped.Eight.Suite.Encoding.global_reduction,
    ``QromOT.BatchOT.Grouped.Eight.one_head_ot,
    ``QromOT.BatchOT.Grouped.Eight.one_head_128,
    ``QromOT.BatchOT.Grouped.Eight.one_head_256,
    ``QromOT.BatchOT.Grouped.Eight.Pivot.pivot_fraction,
    ``QromOT.BatchOT.Grouped.Eight.Pivot.gap_eq,
    ``QromOT.BatchOT.Grouped.Eight.one_head_shared,
    ``QromOT.BatchOT.Grouped.Eight.BCH.dominate,
    ``QromOT.BatchOT.Grouped.Eight.BCH.cancel,
    ``QromOT.BatchOT.Grouped.Eight.BCH.unwrap,
    ``QromOT.BatchOT.Grouped.Eight.BCH.noise_bound,
    ``QromOT.BatchOT.Grouped.Eight.Rate.sender,
    ``QromOT.BatchOT.Grouped.Eight.Rate.receiver,
    ``QromOT.BatchOT.Grouped.Eight.Rate.honest,
    ``QromOT.BatchOT.Grouped.Eight.one_head_concrete,
    ``QromOT.BatchOT.Grouped.Eight.BCH.packing,
    ``QromOT.BatchOT.Grouped.Eight.BCH.spectrum,
    ``QromOT.BatchOT.Grouped.Eight.BCH.arithmetic,
    ``QromOT.BatchOT.Grouped.Eight.BCH.numerical_corollary,
    ``QromOT.BatchOT.Grouped.Eight.BCH.Moment.support_bound,
    ``QromOT.BatchOT.Grouped.Eight.BCH.Moment.bucket_bound,
    ``QromOT.BatchOT.Grouped.Eight.BCH.Moment.Calc.certified,
    ``QromOT.BatchOT.Grouped.Eight.BCH.decoder_rate,
    ``QromOT.BatchOT.Grouped.Eight.one_head_bound,
    -- Concrete reductions
    ``QromOT.BatchOT.FS.Final.fourRound_reference_reduction,
    ``QromOT.BatchOT.FS.Final.fourRound_compact_reduction,
    -- Interactive reductions
    ``QromOT.BatchOTq.Final.batchOT_realizes_batch169_compact_mlwe,
    ``QromOT.BatchOTq.Final.Batch169.receiver169_compact_le,
    ``QromOT.BatchOTq.Final.Batch169.sender169_compact_mlwe_le_div,
    ``QromOT.BatchOTq.Final.Batch169.passive169_compact_mlwe_le_div,
    ``QromOT.BatchOTq.Final.Batch169.both169_compact_eq_zero]
  let results := Checks.collectBatch env names
  unless results.size == names.size do throwError "Incomplete axiom audit"
  let wanted := reports.foldl (init := ({} : NameSet)) fun s n => s.insert n
  let mut selected : NameMap (Array Name) := {}
  for name in names, deps in results do
    unless deps.unresolved.isEmpty do
      throwError "Unresolved dependencies in {name}: {deps.unresolved}"
    for a in deps.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {name}"
    if wanted.contains name then selected := selected.insert name deps.axioms
  -- Report the very same dependencies we checked above, without repeating the traversal.
  for name in reports do
    let some axs := selected.find? name | throwError "Not covered by the audit: {name}"
    if axs.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      logInfo m!"'{name}' depends on axioms: {axs.qsort Name.lt |>.map MessageData.ofConstName |>.toList}"
  IO.println s!"PASS {ot} OT and {cs} CSLib modules, {names.size} declarations"
