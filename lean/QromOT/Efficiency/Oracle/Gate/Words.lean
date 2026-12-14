import QromOT.Efficiency.Oracle.Gate.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse

/-! # Running the compiled gate list over the native device interface -/
namespace QromOT.BatchOT.Global.CertifiedGate
open Cslib Cslib.Crypto.Protocols.UC.Quantum Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

variable {Ch : Type} [DecidableEq Ch] [Finite Ch]

/-- Every command discards the acknowledgement without reading any bits. -/
theorem issueWordCodes_ppt :
    IsOraclePPTOn (encList encPhaseGateCode) encUnit (issueWordCodes (Ch := Ch)) := by
  have hgate : IsOraclePPTOn (encProd (encList encPhaseGateCode) encPhaseGateCode) encUnit
      (fun p => DeviceProgram.gate (Operation := Ch) p.2) := by
    have hword : ComputableInPolyTime
        (fun p : List PhaseGateCode × PhaseGateCode => encPhaseGateCode p.2)
        (encProd (encList encPhaseGateCode) encPhaseGateCode) encBits :=
      (snd _ _).of_enc_eq fun _ => rfl
    exact (IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ Ch)
      (.inl .gate) hword (.const 0)).map (.const ())
  have h := IsOraclePPTOn.mapM_with_of_bounded_output
    (program := fun _ c => DeviceProgram.gate (Operation := Ch) c)
    ⟨false,false,0,[]⟩ (id' (encIn := encList encPhaseGateCode)) hgate
    (.const (encUnit ()).length) (fun _ _ _ _ => le_rfl)
  refine IsOraclePPTOn.of_eq (h.map (f := fun _ => ()) (.const ())) fun cs => ?_
  change (fun _ => ()) <$> cs.mapM (DeviceProgram.gate (Operation := Ch)) = issueWordCodes cs
  induction cs with
  | nil => simp [issueWordCodes]
  | cons c cs ih =>
    simp only [List.mapM_cons, issueWordCodes, map_bind]
    simp
    rw [ih]

theorem filterMap_computable {A B C : Type} {input : A ↪ List Bool}
    {encB : B ↪ List Bool} {encC : C ↪ List Bool} {cs : A → List B} {f : B → Option C}
    (hcs : ComputableInPolyTime cs input (encList encB))
    (hf : ComputableInPolyTime f encB (encSilentOption encC)) :
    ComputableInPolyTime (fun x => (cs x).filterMap f) input (encList encC) := by
  have h : ComputableInPolyTime (fun b => (f b).elim [] (fun c => [c])) encB (encList encC) :=
    optionElimWithInput (body := fun _ c => [c]) hf (const [])
      ((cons encC).comp ((snd _ _).prod (const [])))
  refine (flatMapWithInput (f := fun _ b => (f b).elim [] (fun c => [c]))
    hcs (h.comp (snd _ _))).of_enc_eq fun x => ?_
  congr 1
  induction cs x with
  | nil => rfl
  | cons b bs ih => cases hb : f b <;> simp [hb, ih]

end QromOT.BatchOT.Global.CertifiedGate
