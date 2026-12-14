import QromOT.Efficiency.Oracle.Gate.Dispatch

/-! # Strict gate dispatch on arbitrary cache and header words

Even an oversized history has a fixed behavior. The controller checks the
available scratch space before issuing any command. The proof of agreement
on live executions uses the separate workspace bound.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ List Bool} {a b : A → ℕ}
    {f : (i : A) → (Fin (a i) → Bool) → Fin (b i) → Bool}


theorem guarded_ppt {B : Type} {e : B ↪ List Bool} {s : B → ℕ} {input : B → A}
    (D : CleanXor.Family enc a b f)
    (hi : ComputableInPolyTime input e enc)
    (hs : ComputableInPolyTime s e encUnary)
    {ι : Type} {L I : ι → Type} (word : WordInterface I) {c : ι → ℕ}
    (lend : ∀ j, L j ≃ Fin (c j)) (limit : B → ℕ) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ word.Channel) e encUnit (fun i =>
      qLowerWith word lend (WirePos.frame (Fin.valEmbedding : Fin (s i) ↪ ℕ)
        (a (input i) + b (input i)) (Equiv.refl _)) (limit i)
        ((compile D (input i)).issue (s i))) := by
  have ha := D.input_poly
  have hb := D.output_poly
  have hd := D.work_poly
  have hp : ComputableInPolyTime
      (Function.uncurry (fun i => placeIndex (a i) (b i) (D.work i)))
      (encProd enc encUnary) encUnary := by
    unfold Function.uncurry placeIndex
    fun_prop
  have htest : ComputableInPolyTime (fun i => decide (D.work (input i) ≤ s i)) e encBool := by
    fun_prop
  have hpure : IsOraclePPTOn (Operation := DeviceOperation ⊕ word.Channel) e encUnit
      (fun _ => pure ()) := (ComputableInPolyTime.const ()).isOraclePPTOn
  refine (IsOraclePPTOn.ite htest ((emit D _ hp).preprocess hi) hpure).of_eq fun i => ?_
  by_cases h : D.work (input i) ≤ s i
  · erw [ite_eq_left h, Plan.issue, dite_eq_left h]
    exact (qLowerWith_issueCodes _ _ _ _ _ _ _ (wire_at h) (gate_range D (input i))).symm
  · erw [ite_eq_right h, Plan.issue, dite_eq_right h, qLowerWith_pure]

end QromOT.BatchOT.Global.CertifiedGate
