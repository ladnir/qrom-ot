module

public import EchoOT.NativeImplementationProgram
public import EchoOT.ProofInterface
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic

/-! A generic proof-tape sampler uses the zero oracle. Its calls are identities
and can be erased before inserting its gates in a disjoint live register. -/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def sampleGate (offset : ℕ) : OracleGateCode → OracleCircuit
  | .query => []
  | .gate g => [.gate (shiftPhase offset g)]

@[expose] def sampleCodes (offset : ℕ) (codes : OracleCircuit) : OracleCircuit :=
  codes.flatMap (sampleGate offset)

private theorem sampleGate_polytime {X : Type} {enc : X ↪ List Bool}
    {start : X → ℕ} {instruction : X → OracleGateCode}
    (startTime : ComputableInPolyTime start enc encUnary)
    (insTime : ComputableInPolyTime instruction enc encOracleGateCode) :
    ComputableInPolyTime (fun x => sampleGate (start x) (instruction x))
      enc (encList encOracleGateCode) := by
  let get : OracleGateCode → Option PhaseGateCode := fun
    | .query => none
    | .gate g => some g
  have opt : ComputableInPolyTime (fun x => get (instruction x)) enc (encOption encPhaseGateCode) :=
    insTime.of_enc_eq fun x => by cases instruction x <;> rfl
  have has := (ComputableTidilyInPolyTime.optionIsSome opt.tidy).computableInPolyTime
  have phase := (ComputableTidilyInPolyTime.optionGetDWithInput opt.tidy
    (ComputableInPolyTime.const (false,false,0,[])).tidy).computableInPolyTime
  have gate := OracleGateCode.computableInPolyTime_gate (shiftPhase_polytime startTime phase)
  have present := ComputableInPolyTime.cons' gate (.const [])
  refine (ComputableInPolyTime.ite' has present (.const [])).of_enc_eq (fun x => ?_)
  cases h : instruction x <;> rfl

theorem sampleCodes_polytime {X : Type} {enc : X ↪ List Bool}
    {start : X → ℕ} {codes : X → OracleCircuit}
    (startTime : ComputableInPolyTime start enc encUnary)
    (codesTime : ComputableInPolyTime codes enc (encList encOracleGateCode)) :
    ComputableInPolyTime (fun x => sampleCodes (start x) (codes x)) enc (encList encOracleGateCode) :=
  ComputableInPolyTime.flatMapWithInput codesTime (f := fun x g => sampleGate (start x) g)
    (sampleGate_polytime (startTime.comp (ComputableInPolyTime.fst enc encOracleGateCode))
      (ComputableInPolyTime.snd enc encOracleGateCode))

theorem sampleCodes_queries (offset : ℕ) (codes : OracleCircuit) :
    (sampleCodes offset codes).queryCount = 0 := by
  induction codes with
  | nil => rfl
  | cons g gs ih =>
    simp only [sampleCodes, List.flatMap_cons, OracleCircuit.queryCount_append]
    change (sampleGate offset g).queryCount + (sampleCodes offset gs).queryCount = 0
    rw [ih]
    cases g <;> rfl

theorem sampleCodes_valid {small large offset a b q v : ℕ}
    (fits : offset + small ≤ large) (codes : OracleCircuit)
    (valid : ∀ g ∈ codes, g.WellFormed a b small) :
    ∀ g ∈ sampleCodes offset codes, g.WellFormed q v large := by
  intro gate found
  obtain ⟨g,member,kind⟩ := List.mem_flatMap.mp found
  cases g with
  | query => simp [sampleGate] at kind
  | gate c =>
    simp only [sampleGate, List.mem_singleton] at kind
    subst gate
    exact shiftPhase_wellFormed fits c (valid _ member)

private theorem zero_query {w a b : ℕ} (ψ : Qubits w) :
    (OracleCircuit.toCircuit w (fun (_ : Fin a → Bool) (_ : Fin b) => false) [.query]).eval ψ = ψ := by
  by_cases valid : a+b ≤ w
  · have gates : OracleCircuit.toCircuit w (fun (_ : Fin a → Bool) (_ : Fin b) => false) [.query] =
        [xorQuery (fun _ _ => false) (Fin.castLEEmb valid)] := by
      simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, valid]
    rw [gates]
    have one (x : Fin w → Bool) : Circuit.eval [xorQuery (fun _ _ => false) (Fin.castLEEmb valid)]
        (ket x) = ket x := by
      let E := queryRegisters (Fin.castLEEmb valid) (a := a) (b := b)
      conv_lhs => rw [← E.symm_apply_apply x]
      rw [Circuit.eval_cons, Circuit.eval_nil, xorQuery_eval_ket]
      have additive : (E x).2.1 + (fun _ : Fin b => false) = (E x).2.1 := add_zero _
      rw [additive, E.symm_apply_apply]
    conv_lhs => rw [← sum_smul_ket ψ, map_sum]
    simp only [map_smul, one, sum_smul_ket]
  · simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, valid, Circuit.eval_nil]

/-- The embedded tape sampler acts identically on all surrounding registers. -/
theorem sampleCodes_embed {small large offset a b q v : ℕ}
    (fits : offset + small ≤ large) (codes : OracleCircuit)
    (valid : ∀ g ∈ codes, g.WellFormed a b small)
    (H : (Fin q → Bool) → Fin v → Bool) (base : Fin large → Bool) (ψ : Qubits small) :
    let E := blockEmb offset fits
    (OracleCircuit.toCircuit large H (sampleCodes offset codes)).eval (embedState E base ψ) =
      embedState E base ((OracleCircuit.toCircuit small (fun (_ : Fin a → Bool) (_ : Fin b) => false)
        codes).eval ψ) := by
  dsimp only
  induction codes generalizing ψ with
  | nil => simp [sampleCodes, OracleCircuit.toCircuit, Circuit.eval_nil]
  | cons g gs ih =>
    let zero := fun (_ : Fin a → Bool) (_ : Fin b) => false
    have later := fun code h => valid code (List.mem_cons_of_mem _ h)
    change (OracleCircuit.toCircuit large H
      (sampleGate offset g ++ sampleCodes offset gs)).eval (embedState _ base ψ) =
      embedState _ base ((OracleCircuit.toCircuit small zero ([g] ++ gs)).eval ψ)
    rw [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append, Circuit.eval_append, Circuit.eval_append]
    cases g with
    | query =>
      rw [show sampleGate offset .query = [] from rfl]
      have id0 := zero_query (a := a) (b := b) ψ
      change (OracleCircuit.toCircuit small zero [.query]).eval ψ = ψ at id0
      rw [id0]
      simpa only [OracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil] using ih later ψ
    | gate g =>
      rw [show sampleGate offset (.gate g) = [shiftPhase offset g].map OracleGateCode.gate from rfl,
        OracleCircuit.toCircuit_map_gate,
        show [OracleGateCode.gate g] = [g].map OracleGateCode.gate from rfl, OracleCircuit.toCircuit_map_gate]
      rw [shiftPhase_embed fits g (valid _ (List.mem_cons_self ..))]
      exact ih later _

/-- Fixed placement of the actual uniform tape sampler in a surrounding
native circuit. The source descriptor is chosen from the public input
size. Quantum and classical input preparation still follows the
surrounding circuit's wiring contract. -/
structure SamplerPlacement (F S : UniformOracleCircuitFamily) where
  source : OracleInputSize → OracleInputSize
  sourceTime : ComputableInPolyTime source encOracleInputSize encOracleInputSize
  offset : OracleInputSize → ℕ
  offsetTime : ComputableInPolyTime offset encOracleInputSize encUnary
  fits : ∀ n l, let s := source ⟨n,l⟩
    offset ⟨n,l⟩ + (S.description s.securityParameter s.classicalInputLength).width ≤
      (F.description n l).width

namespace SamplerPlacement

variable {F S : UniformOracleCircuitFamily} (L : SamplerPlacement F S)

@[expose] def codes (n l : ℕ) : OracleCircuit :=
  let s := L.source ⟨n,l⟩
  sampleCodes (L.offset ⟨n,l⟩) (S.description s.securityParameter s.classicalInputLength).instructions

theorem codes_polytime :
    ComputableInPolyTime (fun s : OracleInputSize => L.codes s.securityParameter s.classicalInputLength)
      encOracleInputSize (encList encOracleGateCode) :=
  sampleCodes_polytime L.offsetTime ((encOracleCircuitDescription_instructions_polyTime
    S.computableInPolyTime_description).comp L.sourceTime)

/-- The native sampler stage contributes its actual gates and width but
makes no accesses to either domain of the local oracle. -/
theorem codes_queries (n l : ℕ) : (L.codes n l).queryCount = 0 := sampleCodes_queries ..

/-- Insert the actual tape circuit before the known following role circuit. -/
abbrev prepend : UniformOracleCircuitFamily where
  description n l :=
    let d := F.description n l
    ⟨d.width, d.queryWidth, d.responseWidth, d.quantumInputWidth, d.outputWidth,
      L.codes n l ++ d.instructions⟩
  computableInPolyTime_description := by
    have old := F.computableInPolyTime_description
    exact encOracleCircuitDescription_mk_polyTime
      (encOracleCircuitDescription_width_polyTime old)
      (encOracleCircuitDescription_queryWidth_polyTime old)
      (encOracleCircuitDescription_responseWidth_polyTime old)
      (encOracleCircuitDescription_quantumInputWidth_polyTime old)
      (encOracleCircuitDescription_outputWidth_polyTime old)
      (ComputableInPolyTime.listAppend' L.codes_polytime
        (encOracleCircuitDescription_instructions_polyTime old))
  wellFormed n l := by
    have orig := F.wellFormed n l
    let s := L.source ⟨n,l⟩
    refine ⟨orig.input_le, orig.query_le, orig.output_le, fun g mem => ?_⟩
    rcases List.mem_append.mp mem with sample | later
    · exact sampleCodes_valid (L.fits n l) _ (S.wellFormed s.securityParameter s.classicalInputLength).instructions
        _ sample
    · exact orig.instructions _ later

theorem prepend_queries (n l : ℕ) : ((L.prepend).description n l).instructions.queryCount =
    (F.description n l).instructions.queryCount := by
  change (L.codes n l ++ (F.description n l).instructions).queryCount = _
  simp [OracleCircuit.queryCount_append, L.codes_queries]

theorem prepend_run (n : ℕ) (word : List Bool)
    (H : (Fin (F.description n word.length).queryWidth → Bool) →
      Fin (F.description n word.length).responseWidth → Bool)
    (u : Qubits (F.description n word.length).quantumInputWidth) :
    L.prepend.run n word H u =
      (OracleCircuit.toCircuit _ H (F.description n word.length).instructions).eval
        ((OracleCircuit.toCircuit _ H (L.codes n word.length)).eval (F.initialState n word u)) := by
  rw [UniformOracleCircuitFamily.run_apply]
  have input : L.prepend.initialState n word u = F.initialState n word u := by
    rw [UniformOracleCircuitFamily.initialState_apply, UniformOracleCircuitFamily.initialState_apply]
  rw [input]
  change (OracleCircuit.toCircuit _ H (L.codes n word.length ++
    (F.description n word.length).instructions)).eval _ = _
  rw [OracleCircuit.toCircuit_append, Circuit.eval_append]

end SamplerPlacement
end EchoOT.NativeImplementation
