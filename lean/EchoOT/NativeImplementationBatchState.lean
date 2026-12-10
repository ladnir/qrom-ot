module

public import EchoOT.NativeImplementationBatch
import all EchoOT.NativeImplementationDispatch

/-!
# Retained state during padded native dispatch

A retained logical state is embedded beside an arbitrary vector on private
wires whose classical flags have the prescribed values. Disabled candidates
may evolve the private vector and keep the same logical state.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum LocalUC

/-- The spans allow arbitrary superposition on the surrounding private wires.
On each allowed basis string the same logical quantum state is retained. -/
noncomputable def Retains {logical width : ℕ} (E : Fin logical ↪ Fin width)
    (P : (Fin width → Bool) → Prop) (ψ : Qubits logical) : Submodule ℂ (Qubits width) :=
  Submodule.span ℂ (Set.image (fun x => embedState E x ψ) {x | P x})

theorem Retains.embed_mem {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {P : (Fin width → Bool) → Prop} {ψ : Qubits logical} {x : Fin width → Bool} (h : P x) :
    embedState E x ψ ∈ Retains E P ψ := Submodule.subset_span ⟨x, h, rfl⟩

theorem Retains.eval {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {P : (Fin width → Bool) → Prop} {ψ φ : Qubits logical} (C : Circuit width)
    (basis : ∀ x, P x → C.eval (embedState E x ψ) ∈ Retains E P φ)
    {v : Qubits width} (h : v ∈ Retains E P ψ) :
    C.eval v ∈ Retains E P φ := by
  let T := C.eval.toLinearMap
  have sub : Retains E P ψ ≤ (Retains E P φ).comap T := Submodule.span_le.mpr (by
    rintro _ ⟨x, hx, rfl⟩
    exact basis x hx)
  exact sub h

/-- Every state in the retained subspace factors as the same logical vector
and a vector on the private wires. The private factor cannot affect the
relative phases of the logical input. -/
theorem Retains.factor {logical width : ℕ} {E : Fin logical ↪ Fin width}
    {P : (Fin width → Bool) → Prop} {ψ : Qubits logical} {v : Qubits width}
    (h : v ∈ Retains E P ψ) :
    ∃ spare : ({j // ¬ ∃ i, E i = j} → Bool) → ℂ,
      ∀ z : Fin width → Bool, v.ofLp z = ψ.ofLp (z ∘ E) * spare (z ∘ Subtype.val) := by
  classical
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, _, rfl⟩ := hv
    refine ⟨fun w => if w = x ∘ Subtype.val then 1 else 0, ?_⟩
    intro z
    let off (y : Fin width → Bool) : ({j // ¬ ∃ i, E i = j} → Bool) := y ∘ Subtype.val
    have agreement : AgreeOff E z x ↔ off z = off x := by
      constructor
      · intro agree
        funext j
        exact agree j.val fun i eq => j.property ⟨i,eq⟩
      · intro eq j no
        have good : ¬ ∃ i, E i = j := fun ⟨i,eq⟩ => no i eq
        exact congrFun eq ⟨j,good⟩
    rw [embedState_apply]
    change (if AgreeOff E z x then ψ.ofLp (z ∘ E) else 0) =
      ψ.ofLp (z ∘ E) * (if off z = off x then 1 else 0)
    by_cases agrees : AgreeOff E z x
    · rw [ite_eq_left agrees, ite_eq_left (agreement.mp agrees), mul_one]
    · rw [ite_eq_right agrees, ite_eq_right (fun h => agrees (agreement.mpr h)), mul_zero]
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun z => by simp [ha, hb, mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨b, hb⟩ := hx
    exact ⟨c • b, fun z => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hb]
      ring⟩

/-- Update only the private wires at or above the boundary. -/
def FixedBelow {width : ℕ} (start : ℕ) (P : (Fin width → Bool) → Prop) : Prop :=
  ∀ x y, (∀ i : Fin width, i.val < start → x i = y i) → P x → P y

theorem FixedBelow.mono {width start cap : ℕ} {P : (Fin width → Bool) → Prop}
    (h : FixedBelow start P) (le : start ≤ cap) : FixedBelow cap P :=
  fun x y same hx => h x y (fun i hi => same i (hi.trans_le le)) hx

theorem hadamard_embed_off {logical width : ℕ} (E : Fin logical ↪ Fin width)
    (j : Fin width) (outside : ∀ i, E i ≠ j) (x : Fin width → Bool) (ψ : Qubits logical) :
    Circuit.eval (Circuit.ofCodes width [(true,j.val,[])]) (embedState E x ψ) =
      ∑ b : Bool, ((if x j && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        embedState E (Function.update x j b) ψ := by
  classical
  have glued (z : Fin logical → Bool) (b : Bool) :
      Function.update (glue E z x) j b = glue E z (Function.update x j b) := by
    funext k
    by_cases on : ∃ i, E i = k
    · obtain ⟨i,rfl⟩ := on
      rw [Function.update_of_ne (outside i), glue_apply_emb, glue_apply_emb]
    · have away (i : Fin logical) : E i ≠ k := fun h => on ⟨i,h⟩
      by_cases atJ : k = j
      · subst k
        rw [Function.update_self, glue_of_not _ _ _ outside, Function.update_self]
      · rw [Function.update_of_ne atJ, glue_of_not _ _ _ away, glue_of_not _ _ _ away,
          Function.update_of_ne atJ]
  simp only [embedState_eq_sum, map_sum, map_smul, hadamard_eval_ket, glue_of_not _ _ _ outside,
    glued, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem idleProgram_retains {logical width base : ℕ} (E : Fin logical ↪ Fin width)
    (P : (Fin width → Bool) → Prop) (ψ : Qubits logical) (stays : FixedBelow base P)
    (before : ∀ i, (E i).val < base) (code : OracleCircuit) (fits : base + code.length ≤ width)
    {v : Qubits width} (h : v ∈ Retains E P ψ) :
    Circuit.eval (Circuit.ofCodes width (idleProgram base code)) v ∈ Retains E P ψ := by
  induction code generalizing base v with
  | nil => simpa [idleProgram, Circuit.ofCodes_nil, Circuit.eval_nil] using h
  | cons g gs ih =>
    rw [idleProgram, Circuit.ofCodes_append, Circuit.eval_append]
    apply ih (stays.mono (Nat.le_succ _)) (fun i => (before i).trans (Nat.lt_succ_self _)) (by
      simp only [List.length_cons] at fits
      omega)
    cases g with
    | query => simpa [idleBlock, Circuit.ofCodes_nil, Circuit.eval_nil] using h
    | gate g =>
      by_cases activeH : !g.1 && g.2.1
      · simp only [idleBlock, ite_eq_left activeH]
        apply Retains.eval _ _ h
        intro x hx
        have hb : base < width := by simp only [List.length_cons] at fits; omega
        let d : Fin width := ⟨base,hb⟩
        have outside (i : Fin logical) : E i ≠ d := fun e => by
          have same := congrArg Fin.val e
          have lt := before i
          change (E i).val = base at same
          omega
        change (Circuit.ofCodes width [(true,d.val,[])]).eval (embedState E x ψ) ∈ Retains E P ψ
        rw [hadamard_embed_off E d outside]
        apply Submodule.sum_mem
        intro b _
        apply Submodule.smul_mem
        apply Retains.embed_mem
        apply stays x _ _ hx
        intro i hi
        symm
        apply Function.update_of_ne
        exact fun eq => (Nat.ne_of_lt hi) (congrArg Fin.val eq)
      · simpa [idleBlock, activeH, Circuit.ofCodes_nil, Circuit.eval_nil] using h

theorem ProgramLayout.IdleState.embed {L : ProgramLayout} {logical width : ℕ}
    (E : Fin logical ↪ Fin width) (before : ∀ i, L.address ≤ (E i).val)
    (sel : ∀ i, (E i).val < L.selector) (scratch : ∀ i, (E i).val < L.scratch)
    (x : Fin width → Bool) (hx : L.Idle x) (ψ : Qubits logical) :
    L.IdleState (embedState E x ψ) := by
  intro y notIdle
  have other : ¬ AgreeOff E y x := by
    intro same
    have agree (j : ℕ) (no : ∀ i, (E i).val ≠ j) : readBit y j = readBit x j := by
      by_cases hj : j < width
      · rw [readBit_of_lt _ hj, readBit_of_lt _ hj]
        exact same ⟨j,hj⟩ (fun i eq => no i (congrArg Fin.val eq))
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    apply notIdle
    exact ⟨(agree _ (fun i => Nat.ne_of_lt (sel i))).trans hx.1,
      (agree _ (fun i => Nat.ne_of_lt (scratch i))).trans hx.2.1,
      fun j hj => (agree _ (fun i => (Nat.ne_of_lt (hj.trans_le (before i))).symm)).trans (hx.2.2 j hj)⟩
  rw [embedState_apply, ite_eq_right other]

section Batch

variable {O : Oracle} (A : Controller O) (cap : ℕ → ℕ) (n chosen : ℕ)

private abbrev width := batchWidth A cap n
private abbrev layout := batchLayout A cap n

/-- One-hot selector state and zero physical address and conjunction scratch.
Dummy values are private and unrestricted. -/
@[expose] def BatchReady (x : Fin (batchWidth A cap n) → Bool) : Prop :=
  (∀ j < (batchLayout A cap n 0).address, readBit x j = false) ∧
    readBit x (batchLayout A cap n 0).scratch = false ∧
    ∀ i < candidateCount A n, readBit x (batchLayout A cap n i).selector = decide (i = chosen)

private theorem batchReady_fixed (j : ℕ) :
    FixedBelow ((layout A cap n j).dummyBase) (BatchReady A cap n chosen) := by
  intro x y same hx
  have compare (i : ℕ) (hi : i < (layout A cap n j).dummyBase) : readBit x i = readBit y i := by
    by_cases hw : i < width A cap n
    · rw [readBit_of_lt _ hw, readBit_of_lt _ hw]
      exact same ⟨i,hw⟩ hi
    · have hw' : batchWidth A cap n ≤ i := Nat.le_of_not_gt hw
      rw [readBit_of_le _ hw', readBit_of_le _ hw']
  have address (i : ℕ) (hi : i < (layout A cap n 0).address) :
      i < (layout A cap n j).dummyBase := by
    simp only [batchLayout, batchRegisters] at hi ⊢
    omega
  have scratch : (layout A cap n 0).scratch < (layout A cap n j).dummyBase := by
    simp only [batchLayout, batchRegisters]
    omega
  have selector (i : ℕ) (hi : i < candidateCount A n) :
      (layout A cap n i).selector < (layout A cap n j).dummyBase := by
    simp only [batchLayout, batchRegisters]
    omega
  exact ⟨fun i hi => (compare i (address i hi)).symm.trans (hx.1 i hi),
    (compare _ scratch).symm.trans hx.2.1,
    fun i hi => (compare _ (selector i hi)).symm.trans (hx.2.2 i hi)⟩

variable
  (bounded : ∀ i, i < candidateCount A n →
    (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
  (admitted : chosen < candidateCount A n)

abbrev batchSourceBlock :
    Fin (A.circuit.description n chosen).width ↪ Fin (batchWidth A cap n) :=
  let valid := batchLayout_valid A cap n chosen admitted (bounded chosen admitted)
  blockEmb (batchLayout A cap n chosen).offset (valid.afterSource.trans valid.selector_lt.le)

private theorem nextCandidate (i : ℕ) (hi : i < candidateCount A n)
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (ψ : Qubits (A.circuit.description n chosen).width) (v : Qubits (width A cap n))
    (h : v ∈ Retains (batchSourceBlock A cap n chosen bounded admitted) (BatchReady A cap n chosen) ψ) :
    Circuit.eval (OracleCircuit.toCircuit (width A cap n) H
        (guardProgram (layout A cap n i) (A.circuit.description n i).instructions)) v ∈
      Retains (batchSourceBlock A cap n chosen bounded admitted) (BatchReady A cap n chosen)
        (if i = chosen then
          (OracleCircuit.toCircuit (A.circuit.description n chosen).width H
            (A.circuit.description n chosen).instructions).eval ψ else ψ) := by
  have fit := batchLayout_valid A cap n i hi (bounded i hi)
  have form := (A.circuit.wellFormed n i).instructions
  rw [A.query_width n i, A.answer_width n i, ← A.query_width n 0, ← A.answer_width n 0] at form
  apply Retains.eval _ _ h
  intro x ready
  by_cases which : i = chosen
  · subst i
    have sel : x ⟨(layout A cap n chosen).selector, fit.selector_lt⟩ = true := by
      simpa only [readBit_of_lt _ fit.selector_lt, decide_true] using ready.2.2 chosen hi
    have sb : (layout A cap n chosen).scratch < width A cap n := by
      have a := fit.dummyAfter
      have b := fit.fits
      change (batchLayout A cap n chosen).scratch < batchWidth A cap n
      omega
    have sc : x ⟨(layout A cap n chosen).scratch, sb⟩ = false := by
      have readyScratch := ready.2.1
      have same : (layout A cap n 0).scratch = (layout A cap n chosen).scratch := rfl
      rw [same, readBit_of_lt _ sb] at readyScratch
      exact readyScratch
    have pc (j : Fin (width A cap n)) (hj : j.val < (layout A cap n chosen).address) : x j = false :=
      (readBit_fin _ j).symm.trans (ready.1 _ hj)
    erw [guardProgram_active _ fit form H x sel sc pc]
    simp only [ite_true]
    exact Retains.embed_mem ready
  · rw [ite_eq_right which]
    let E := batchSourceBlock A cap n chosen bounded admitted
    have L : (layout A cap n i).Idle x := ⟨by
      simpa only [decide_eq_false which] using ready.2.2 i hi, ready.2.1, ready.1⟩
    have low (j : Fin (A.circuit.description n chosen).width) : (layout A cap n i).address ≤ (E j).val := by
      simp only [E, blockEmb_apply_val, batchLayout, batchRegisters]
      omega
    have below (j : Fin (A.circuit.description n chosen).width) : (E j).val < (layout A cap n i).selector := by
      have b := bounded chosen admitted
      have jlt := j.isLt
      simp only [E, blockEmb_apply_val, batchLayout, batchRegisters]
      omega
    have past j := (below j).trans fit.scratchAfter
    have quiet := ProgramLayout.IdleState.embed E low below past x L ψ
    erw [guardProgram_idle _ fit form H _ quiet]
    exact idleProgram_retains E _ ψ (batchReady_fixed A cap n chosen i)
      (fun j => (past j).trans fit.dummyAfter) _ fit.fits (Retains.embed_mem ready)

/-- The padded batch applies exactly the selected native program to the logical
state, with every other candidate confined to the private garbage factor. -/
theorem batchProgram_retains
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (ψ : Qubits (A.circuit.description n chosen).width) (v : Qubits (batchWidth A cap n))
    (h : v ∈ Retains (batchSourceBlock A cap n chosen bounded admitted) (BatchReady A cap n chosen) ψ) :
    Circuit.eval (OracleCircuit.toCircuit (batchWidth A cap n) H (batchProgram A cap n)) v ∈
      Retains (batchSourceBlock A cap n chosen bounded admitted) (BatchReady A cap n chosen)
        (Circuit.eval (OracleCircuit.toCircuit (A.circuit.description n chosen).width H
          (A.circuit.description n chosen).instructions) ψ) := by
  let C (i : ℕ) := guardProgram (batchLayout A cap n i) (A.circuit.description n i).instructions
  let step := (OracleCircuit.toCircuit (A.circuit.description n chosen).width H
    (A.circuit.description n chosen).instructions).eval
  let R := Retains (batchSourceBlock A cap n chosen bounded admitted) (BatchReady A cap n chosen)
  have run (seen : List ℕ) (nodup : seen.Nodup) (indices : ∀ i ∈ seen, i < candidateCount A n)
      (u : Qubits (A.circuit.description n chosen).width) (w : Qubits (batchWidth A cap n))
      (valid : w ∈ R u) :
      Circuit.eval (OracleCircuit.toCircuit (batchWidth A cap n) H (seen.flatMap C)) w ∈
        R (if chosen ∈ seen then step u else u) := by
    classical
    induction seen generalizing u w with
    | nil => simpa [OracleCircuit.toCircuit, Circuit.eval_nil] using valid
    | cons i is ih =>
      have headIndex := indices i (List.mem_cons_self ..)
      have nodupTail := (List.nodup_cons.mp nodup).2
      have indicesTail (j : ℕ) (hj : j ∈ is) := indices j (List.mem_cons_of_mem _ hj)
      have one := nextCandidate A cap n chosen bounded admitted i headIndex H u w valid
      simp only [List.flatMap_cons, OracleCircuit.toCircuit_append, Circuit.eval_append]
      by_cases atHead : i = chosen
      · have one' : ((OracleCircuit.toCircuit (batchWidth A cap n) H (C i)).eval w) ∈ R (step u) := by
          simpa [atHead, C, R, step] using one
        have noTail : chosen ∉ is := atHead ▸ (List.nodup_cons.mp nodup).1
        simpa [atHead, noTail] using ih nodupTail indicesTail _ _ one'
      · have one' : ((OracleCircuit.toCircuit (batchWidth A cap n) H (C i)).eval w) ∈ R u := by
          simpa [atHead, C, R] using one
        simpa [Ne.symm atHead] using ih nodupTail indicesTail _ _ one'
  have chosenMem := List.mem_range.mpr admitted
  simpa [batchProgram, chosenMem, C, step, R] using
    run (List.range (candidateCount A n)) List.nodup_range
      (fun _ hi => List.mem_range.mp hi) ψ v h

end Batch

end EchoOT.NativeImplementation
