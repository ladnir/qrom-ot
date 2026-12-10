module

public import EchoOT.HonestSimulationDecisionCodec
public import EchoOT.NativeQuantumTapeFactor
public import EchoOT.NativeImplementationPrep
public import EchoOT.HonestSimulationRolePublic
import all EchoOT.PackedPorts
import all EchoOT.LocalUC
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform

/-! A fixed-length sampler input, derived from the canonical packed public
setup word. The external protocol port still uses its original framed
word. Fixing the private sampler input length lets one native description
serve every setup with the same public security parameter. -/

public section

namespace EchoOT.NativeImplementation

open LocalUC Turing.MultiTapeTM Cslib.Quantum
open HonestSimulation.Decision.Packed HonestSimulation.Role
open scoped NNReal

/-- The data is unchanged and can be recovered before looking at the padding. -/
@[expose] def fixedWord (cap : ℕ) (raw : Word) : Word :=
  Turing.MultiTapeTM.frame raw ++ List.replicate (cap - (Turing.MultiTapeTM.frame raw).length) false

theorem fixedWord_decode (cap : ℕ) (raw : Word) :
    unframe (fixedWord cap raw) = raw := by
  exact unframe_frame_append raw _

theorem fixedWord_length (cap : ℕ) (raw : Word)
    (fits : (Turing.MultiTapeTM.frame raw).length ≤ cap) :
    (fixedWord cap raw).length = cap := by
  simp [fixedWord, length_frame]
  rw [length_frame] at fits
  omega

theorem fixedWord_polytime {X : Type} {enc : X ↪ Word} {cap : X → ℕ} {raw : X → Word}
    (capTime : ComputableInPolyTime cap enc encUnary)
    (rawTime : ComputableInPolyTime raw enc encBits) :
    ComputableInPolyTime (fun x => fixedWord (cap x) (raw x)) enc encBits := by
  have paired := rawTime.prod (ComputableInPolyTime.const (encOut := encBits) ([] : Word))
  have framed : ComputableInPolyTime (fun x => Turing.MultiTapeTM.frame (raw x)) enc encBits :=
    (ComputableInPolyTime.encoding_comp paired).of_enc_eq (fun _ => by simp [encPair_apply])
  have pad := ComputableInPolyTime.unary_sub' capTime (ComputableInPolyTime.length_bits_comp framed)
  have zeros := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate pad (ComputableInPolyTime.const false))
  exact ComputableInPolyTime.bitsAppend framed zeros

/-- This code uses the canonical matrix word on the native public port,
framed and zero padded to a public size. It does not change anything on
the wire. -/
@[expose] def setupSamplerLength (p : PackedInstance.Parameters) (n : ℕ) : ℕ :=
  2 * challengeLength p n + 1

abbrev setupSamplerCode (p : PackedInstance.Parameters) (n : ℕ) : p.Matrix n ↪ Word where
  toFun x := fixedWord (setupSamplerLength p n) ((matrixFormat p n).enc x)
  inj' := by
    intro a b eq
    apply (matrixFormat p n).enc.injective
    simpa only [fixedWord_decode] using congrArg unframe eq

theorem setupSamplerCode_length (p : PackedInstance.Parameters) (n : ℕ) (a : p.Matrix n) :
    (setupSamplerCode p n a).length = setupSamplerLength p n := by
  apply fixedWord_length
  rw [length_frame]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (matrixCode_within_challengeLength p n a)) 1

theorem setupSamplerLength_polytime (p : PackedInstance.Parameters)
    (time : ComputableInPolyTime (challengeLength p) encUnary encUnary) :
    ComputableInPolyTime (setupSamplerLength p) encUnary encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) time) (.const 1)

/-- Select the sampler's input length from the public parameter alone.
Its input register is populated with the framed setup before this stage. -/
def setupSamplerPlacement {F S : UniformOracleCircuitFamily}
    (p : PackedInstance.Parameters)
    (time : ComputableInPolyTime (challengeLength p) encUnary encUnary)
    (offset : OracleInputSize → ℕ)
    (offsetTime : ComputableInPolyTime offset encOracleInputSize encUnary)
    (fits : ∀ n l, offset ⟨n,l⟩ + (S.description n (setupSamplerLength p n)).width ≤
      (F.description n l).width) :
    SamplerPlacement F S where
  source := fun i => ⟨i.securityParameter, setupSamplerLength p i.securityParameter⟩
  sourceTime := by
    have n := encOracleInputSize_securityParameter_polyTime ComputableInPolyTime.id'
    exact encOracleInputSize_mk_polyTime n ((setupSamplerLength_polytime p time).comp n)
  offset := offset
  offsetTime := offsetTime
  fits := fits

/-- This is evaluated on the actual capped word before the sampler slot.
The raw setup under the two role bits is copied without decoding scalar
residues. Consequently the wrapper need not recognize the mailbox. -/
@[expose] def samplerSetupFromView (p : PackedInstance.Parameters) (n : ℕ) (view : Word) : Word :=
  fixedWord (setupSamplerLength p n) ((publicPart view).drop 2)

theorem samplerSetupFromView_polytime (p : PackedInstance.Parameters)
    (time : ComputableInPolyTime (challengeLength p) encUnary encUnary) :
    ComputableInPolyTime (fun s : OracleInputSize × Word =>
      samplerSetupFromView p s.1.securityParameter s.2)
      (encPair encOracleInputSize encBits) encBits := by
  have fst := ComputableInPolyTime.fst encOracleInputSize encBits
  have snd := ComputableInPolyTime.snd encOracleInputSize encBits
  exact fixedWord_polytime
    ((setupSamplerLength_polytime p time).comp (encOracleInputSize_securityParameter_polyTime fst))
    (ComputableInPolyTime.bitsDropWithInput (publicPart_polytime.comp snd)
      (ComputableInPolyTime.const 2))

section PackedInput
attribute [local instance] PackedInstance.Parameters.prime

variable (p : PackedInstance.Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] [∀ n, DecidableEq (Q n)]
variable (B : PackedInstance.Backend p Q V Proof PC SC)
  (D : ProofDomains.Family p.Keys Q V Pad)
  (proof : ∀ n, PackedCodec.Format (Proof n)) (value : ∀ n, PackedCodec.Format (V n))

theorem samplerSetupFromView_native (C : Controller D.oracle) (n : ℕ)
    (corrupt : Finset (Fin 2)) (matrix : p.Matrix n) (mail : Mail)
    (fits : let I := PackedInstance.instanceAt p B D (PackedPorts.ports p B D proof value)
      (Turing.MultiTapeTM.frame (I.publicWord n corrupt matrix)).length ≤ C.receive.eval n) :
    let I := PackedInstance.instanceAt p B D (PackedPorts.ports p B D proof value)
    samplerSetupFromView p n (C.read n (LocalUC.frame (I.publicWord n corrupt matrix) mail)) =
      setupSamplerCode p n matrix := by
  dsimp only at fits ⊢
  unfold samplerSetupFromView
  rw [publicPart_read C _ mail fits]
  simp only [Instance.publicWord, List.drop_succ_cons, List.drop_zero, PackedInstance.instanceAt, PackedPorts.ports]
  rfl

end PackedInput
open Finset in
private theorem readMass {Small : Type} [Fintype Small]
    (v : EuclideanSpace ℂ Small) (unit : ‖v‖ = 1) (read : Small → Word) (target : Word) :
    measureProb v (univ.filter fun x => read x = target) = ((measureOut v unit read) target).toReal := by
  classical
  unfold measureProb measureOut
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, sum_filter]
  · apply sum_congr rfl
    intro x _
    by_cases yes : read x = target
    · simp [yes, Cslib.Quantum.measure]
    · simp [yes, Ne.symm yes]
  · intro x _
    split
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

section TapeMass

variable (p : PackedInstance.Parameters) {Tape : ℕ → Type}
  {code : ∀ n, Tape n ↪ Word} {law : ∀ n, p.Matrix n → PMF (Tape n)} {ε : ℕ → ℝ≥0}
variable (sample : ProofInterface.UniformTape (setupSamplerCode p) code law ε)
variable (F : UniformOracleCircuitFamily)
variable (time : ComputableInPolyTime (challengeLength p) encUnary encUnary)
variable (offset : OracleInputSize → ℕ)
variable (offsetTime : ComputableInPolyTime offset encOracleInputSize encUnary)
variable (fits : ∀ n l, offset ⟨n,l⟩ + (sample.circuit.description n (setupSamplerLength p n)).width ≤
  (F.description n l).width)
variable (n l : ℕ) (matrix : p.Matrix n)

set_option maxHeartbeats 500000 in
/-- The exact native readout on the prepared canonical setup window has
the advertised proof tape law, multiplied by the Born weight of the
arbitrary retained outside state. No assumed relation over final scores
is used. -/
theorem packed_sampler_mass
    (H : (Fin (F.description n l).queryWidth → Bool) → Fin (F.description n l).responseWidth → Bool) :
    let word := setupSamplerCode p n matrix
    let d := sample.circuit.description n word.length
    let f := F.description n l
    let bound : offset ⟨n,l⟩ + d.width ≤ f.width := by
      change offset ⟨n,l⟩ + (sample.circuit.description n (setupSamplerCode p n matrix).length).width ≤ (F.description n l).width
      rw [setupSamplerCode_length]
      exact fits n l
    let e := blockEmb (offset ⟨n,l⟩) bound
    ∀ (v : EuclideanSpace ℂ (Spare e)) (target : Word),
      let zero : Qubits d.quantumInputWidth := ket (fun _ => false)
      let next := (OracleCircuit.toCircuit f.width H
        ((setupSamplerPlacement p time offset offsetTime fits).codes n l)).eval
          (joinTape e v (sample.circuit.initialState n word zero))
      measureProb next (Finset.univ.filter fun z =>
        (List.ofFn fun j => (z ∘ e) (Fin.castLEEmb (sample.circuit.wellFormed n word.length).output_le j)) =
          target) = (((sample.sampled n matrix).map (code n)) target).toReal * ‖v‖ ^ 2 := by
  classical
  dsimp only
  intro v target
  let word := setupSamplerCode p n matrix
  let C := sample.circuit
  let d := C.description n word.length
  let z : Qubits d.quantumInputWidth := ket (fun _ => false)
  let get : (Fin d.width → Bool) → Word :=
    fun a => List.ofFn fun j => a (Fin.castLEEmb (C.wellFormed n word.length).output_le j)
  let f := F.description n l
  have place : offset ⟨n,l⟩ + d.width ≤ f.width := by
    change offset ⟨n,l⟩ + (C.description n (setupSamplerCode p n matrix).length).width ≤ f.width
    rw [setupSamplerCode_length]
    exact fits n l
  let e := blockEmb (offset ⟨n,l⟩) place
  let g := C.run n word (fun _ _ => false) z
  have nativeCodes : (setupSamplerPlacement p time offset offsetTime fits).codes n l =
      sampleCodes (offset ⟨n,l⟩) d.instructions := by
    simp only [SamplerPlacement.codes, setupSamplerPlacement, d, word, setupSamplerCode_length]
    rfl
  have sample_eq :=
    sampleCodes_factor place d.instructions (C.wellFormed n word.length).instructions H v (C.initialState n word z)
  change measureProb _ (Finset.univ.filter fun x => get (x ∘ e) = target) = _
  rw [nativeCodes, sample_eq, ← C.run_apply]
  let good := Finset.univ.filter (fun x => get x = target)
  have assembled : (Finset.univ.filter fun x => get (x ∘ e) = target) =
      Finset.univ.filter (fun x => x ∘ e ∈ good) := by ext x; simp [good]
  rw [assembled, joinTape_weight]
  have normalized : ‖g‖ = 1 := (C.run n word (fun _ _ => false)).norm_map z |>.trans (norm_ket _)
  rw [readMass g normalized get target]
  have output := sample.outputLaw n matrix z (norm_ket _)
  rw [C.output_eq] at output
  exact congrArg (fun m : PMF Word => (m target).toReal * ‖v‖ ^ 2) output

end TapeMass

end EchoOT.NativeImplementation

