import QromOT.Efficiency.Execution.Xor
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! # Uniform word programs for elementary register loads and measurements -/

noncomputable section
namespace QromOT.BatchOT.Global.BasisGates

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime

variable {Ch : Type}

def flipAt (j : ℕ) : FunctionOracleComp (DeviceOperation ⊕ Ch) Unit :=
  DeviceProgram.gate (gateCodeAt Gate.not (fun _ => j))

def loadAt (pos : List ℕ) (v : List Bool) : FunctionOracleComp (DeviceOperation ⊕ Ch) Unit :=
  (fun _ => ()) <$> ((pos.zip v).filter Prod.snd).mapM (fun x => flipAt x.1)

def measureAt (pos : List ℕ) : FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  pos.mapM fun j => DeviceProgram.requestBit (.inl .measure) (encUnary j)

section Uniform

variable [DecidableEq Ch] [Finite Ch] {α : Type} {input : α ↪ List Bool}
  {p : α → List ℕ} {v : α → List Bool}

private theorem flipAt_ppt : IsOraclePPTOn (Operation := DeviceOperation ⊕ Ch)
    (encProd input (encProd encUnary encBool)) encUnit (fun x => flipAt x.2.1) := by
  have hpos := (fst encUnary encBool).comp (snd input (encProd encUnary encBool))
  refine IsOraclePPTOn.of_eq ((IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ Ch)
    (.inl .gate) (computable_gateCodeAt Gate.not (p := fun (x : α × ℕ × Bool) _ => x.2.1)
      (fun _ => hpos)) (.const 0)).map (.const ())) fun _ => rfl

private theorem selected_ppt (hp : ComputableInPolyTime p input (encList encUnary))
    (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun x => ((p x).zip (v x)).filter Prod.snd)
    input (encList (encProd encUnary encBool)) := by
  have pairs := (ComputableInPolyTime.zip encUnary encBool).comp
    (hp.prod (bitsToList.comp hv))
  exact (ComputableInPolyTime.filter (snd encUnary encBool)).comp pairs

theorem loadAt_ppt (hp : ComputableInPolyTime p input (encList encUnary))
    (hv : ComputableInPolyTime v input encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Ch) input encUnit
      (fun x => loadAt (p x) (v x)) := by
  exact (IsOraclePPTOn.mapMWith (input := input) (item := encProd encUnary encBool)
    (output := encUnit) (list := fun x => ((p x).zip (v x)).filter Prod.snd)
    (program := fun _ j => flipAt (Ch := Ch) j.1)
    (selected_ppt hp hv) (flipAt_ppt (Ch := Ch) (input := input))).map (.const ())

theorem measureAt_ppt (hp : ComputableInPolyTime p input (encList encUnary)) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Ch) input encBits
      (fun x => measureAt (p x)) := by
  have hm := DeviceProgram.isOraclePPTOn_requestBit (Operation := Ch) _
    (.inl .measure) (snd input encUnary).encoding_comp
  have h := IsOraclePPTOn.mapMWith
    (program := fun _ j => DeviceProgram.requestBit (.inl .measure) (encUnary j))
    hp hm
  exact (h.map listToBits).of_eq fun _ => id_map _

end Uniform

section Lowering

variable {W ι : Type} {L I : ι → Type} {c : ι → ℕ} (w : WordInterface I)
    (lend : ∀ i, L i ≃ Fin (c i)) (p : WirePos W) (limit : ℕ)

theorem lower_measure {n : ℕ} (e : Fin n ↪ W) :
    (List.ofFn <$> qLowerWith w lend p limit
        (ProbOracleComp.query (spec := QPorts W L I) (.inl ⟨n,e,.measure⟩))) =
      measureAt (List.ofFn fun i => p (e i)) := by
  rw [qLowerWith, ProbOracleComp.simulate_query]
  change (List.ofFn <$> measureBits (Ch := w.Channel) n (fun i => p (e i))) = _
  unfold measureAt
  induction n with
  | zero => simp [measureBits]
  | succ n ih =>
    erw [List.ofFn_succ, List.mapM_cons, ← ih ((Fin.succEmb n).trans e), measureBits]
    simp only [map_bind, bind_map_left, map_pure, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]
    rfl

private theorem zip_ofFn {n : ℕ} (a : Fin n → ℕ) (b : Fin n → Bool) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i, b i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.zip_cons_cons, ih]

theorem lower_load {n : ℕ} (e : Fin n ↪ W) (v : Fin n → Bool) :
    qLowerWith w lend p limit (load e v) =
      loadAt (List.ofFn fun i => p (e i)) (List.ofFn v) := by
  rw [loadAt, zip_ofFn, List.ofFn_eq_map, List.filter_map, List.mapM_map]
  change qLowerWith w lend p limit (emit e ((List.finRange n).filter v)) =
    (fun _ => ()) <$> ((List.finRange n).filter v).mapM (fun i => flipAt (p (e i)))
  generalize (List.finRange n).filter v = l
  induction l with
  | nil => simp [emit]
  | cons i l ih =>
    rw [emit, qLowerWith_bind, List.mapM_cons]
    simp only [ih, map_bind, map_pure]
    rw [qLowerWith, ProbOracleComp.simulate_query]
    simp only [qLowerQuery, lowerOp_unitary _ _ elementary_not, map_eq_bind_pure_comp]
    rfl

end Lowering
end QromOT.BatchOT.Global.BasisGates
