import QromOT.Efficiency.Oracle.Gate.Time
import QromOT.Efficiency.Oracle.Gate.Run
import QromOT.Efficiency.Oracle.Gate.Words
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link

/-! # Strict polynomial-time lowering of a uniform clean oracle -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ List Bool} {a b : A → ℕ}
    {f : (i : A) → (Fin (a i) → Bool) → Fin (b i) → Bool}

theorem gates_remap (D : CleanXor.Family enc a b f)
    (φ : A → ℕ → ℕ) (hp : ComputableInPolyTime (Function.uncurry φ)
      (encProd enc encUnary) encUnary) :
    ComputableInPolyTime (fun i => (phase (D.gates i)).map ((fun g : PhaseGateCode => g.relabel (φ i)))) enc
      (encList encPhaseGateCode) := by
  have hg := D.gates_poly
  simp only [phase,List.map_map, Function.comp_def,PhaseGateCode.relabel, GateCode.relabel]
  unfold Function.uncurry at hp
  fun_prop

theorem emit {Ch : Type} [Finite Ch] [DecidableEq Ch] (D : CleanXor.Family enc a b f)
    (φ : A → ℕ → ℕ) (hp : ComputableInPolyTime (Function.uncurry φ)
      (encProd enc encUnary) encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Ch) enc encUnit fun i =>
      issueWordCodes ((phase (D.gates i)).filterMap (canonicalGateCode? ∘ (fun g : PhaseGateCode => g.relabel (φ i)))) := by
  refine IsOraclePPTOn.of_eq (issueWordCodes_ppt.preprocess
    (filterMap_computable (gates_remap D φ hp) computableInPolyTime_canonicalGateCode?)) ?_
  intro i
  rw [List.filterMap_map]

theorem gate_range (D : CleanXor.Family enc a b f) (i : A) :
    ∀ c ∈ phase (D.gates i), ∀ j ∈ c.gate.target :: c.gate.controls, j < a i + D.work i + b i := by
  intro c hc
  obtain ⟨⟨h,t,cs⟩,hg,rfl⟩ := List.mem_map.mp hc
  obtain ⟨rfl,hw⟩ := (D.correct i).1 _ hg
  exact hw.2.2


/-- The local register is work space. The caller lends the address followed
by the answer. Relabeling the circuit operands avoids a register shuffle. -/
def placeIndex (a b w j : ℕ) : ℕ :=
  if j < a then j else if j < a + w then b + j else j - w

def wires {a b w s : ℕ} (hw : w ≤ s) : Fin (a+w+b) ↪ (Fin s ⊕ Fin (a+b)) where
  toFun j :=
    if h : j.val < a then .inr ⟨j.val, by omega⟩
    else if h' : j.val < a + w then .inl ⟨j.val-a,by omega⟩
    else .inr ⟨j.val-w,by omega⟩
  inj' := by
    intro i j h
    dsimp at h
    split_ifs at h <;> simp_all only [Sum.inr.injEq,Sum.inl.injEq,Fin.mk.injEq] <;> omega

theorem wire_at {a b w s : ℕ} (hw : w ≤ s) (j : Fin (a+w+b)) :
    placeIndex a b w j =
      WirePos.frame (Fin.valEmbedding : Fin s ↪ ℕ) (a+b) (Equiv.refl _)
        (wires (a := a) (b := b) hw j) := by
  change placeIndex a b w j = WirePos.frame (Fin.valEmbedding : Fin s ↪ ℕ) (a+b) (Equiv.refl _)
    (if h : j.val < a then .inr ⟨j.val, by omega⟩
     else if h' : j.val < a + w then .inl ⟨j.val-a,by omega⟩
     else .inr ⟨j.val-w,by omega⟩)
  unfold placeIndex
  split_ifs <;> simp [WirePos.frame]
  omega

theorem placed_ppt {s : A → ℕ} (D : CleanXor.Family enc a b f)
    (hw : ∀ i, D.work i ≤ s i)
    {ι : Type} {L I : ι → Type} (word : WordInterface I) {c : ι → ℕ}
    (lend : ∀ j, L j ≃ Fin (c j)) (limit : A → ℕ) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ word.Channel) enc encUnit (fun i =>
      qLowerWith word lend (WirePos.frame (Fin.valEmbedding : Fin (s i) ↪ ℕ)
        (a i + b i) (Equiv.refl _)) (limit i)
        (issueCodes (wires (a := a i) (b := b i) (hw i)) (phase (D.gates i)))) := by
  have ha := D.input_poly
  have hb := D.output_poly
  have hd := D.work_poly
  have hp : ComputableInPolyTime
      (Function.uncurry (fun i => placeIndex (a i) (b i) (D.work i)))
      (encProd enc encUnary) encUnary := by
    unfold Function.uncurry placeIndex
    fun_prop
  refine (emit D _ hp).of_eq fun i => ?_
  exact (qLowerWith_issueCodes _ _ _ _ _ _ _ (wire_at (hw i)) (gate_range D i)).symm

end QromOT.BatchOT.Global.CertifiedGate
