import QromOT.Efficiency.Simulator.Receiver.Stages
import QromOT.Efficiency.Simulator.WordBranch
import QromOT.Efficiency.Simulator.PayloadWords

/-! # Typed correction branch composition with explicit port and sparse stages -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike
open Turing.MultiTapeTM
open CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTSparse (table)

variable {α Op : Type} [DecidableEq Op] [Finite Op]
    {i : α ↪ List Bool} {P : α → Params}
    (D : (a : α) → Fields (P a))
    (mem : (a : α) → ReceiverCore.Memory (P a))
    (f5 : (a : α) → (P a).Flight5)

abbrev CorrectionResult (P : Params) := Option (FS.Message P) × ReceiverCore.Memory P

def correctionQuiet {Q : Params} (s : ReceiverCore.Memory Q) (m : Q.Flight5) :
    CorrectionResult Q := (none,{s with rOut := some (.f5 m)})

def correctionPayload {Q : Params} (s : ReceiverCore.Memory Q) (m : Q.Flight5) (v : Q.Output)
    (T : Q.Table) : CorrectionResult Q :=
  let f6 : Q.Flight6 := (s.ζ, simF6 s.r s.ζ T m s.oM v)
  (some (.payload f6),{s with phase := .done m, out := some (.f6 f6), rOut := some (.f5 m)})

def correctionPipeline
    (status choose deliver output : (a : α) → FunctionOracleComp Op (FRep (P a)))
    (payload : (a : α) → (P a).Output → FunctionOracleComp Op (CorrectionResult (P a)))
    (a : α) : FunctionOracleComp Op (CorrectionResult (P a)) := do
  let st ← status a
  if ready st then
    let _ ← choose a
    let _ ← deliver a
    let out ← output a
    match out with
    | .inl (some (.delivered v)) => payload a v
    | _ => pure (correctionQuiet (mem a) (f5 a))
  else pure (correctionQuiet (mem a) (f5 a))

variable (repCode : (a : α) → BitCode (FRep (P a))) (outCode : (a : α) → BitCode (CorrectionResult (P a)))
    {status choose deliver output : (a : α) → FunctionOracleComp Op (FRep (P a))}
    {payload : (a : α) → (P a).Output → FunctionOracleComp Op (CorrectionResult (P a))}

/-- Assemble the correction handler from individually certified native calls
and its delivered-output sparse continuation. The guard operates on the
canonical word for the actual typed status reply. -/
def correctionPipelineStage
    (st : WordStage i repCode status)
    (ch : WordStage i repCode choose)
    (dl : WordStage i repCode deliver)
    (ot : WordStage i repCode output)
    (quiet : ComputableInPolyTime (fun a => word (outCode a) (correctionQuiet (mem a) (f5 a))) i encBits)
    (readyWord : α × List Bool → Bool)
    (readyPPT : ComputableInPolyTime readyWord (encProd i encBits) encBool)
    (readyEq : ∀ a r, readyWord (a,word (repCode a) r) = ready r)
    (finishRaw : α × List Bool → FunctionOracleComp Op (List Bool))
    (finishPPT : IsOraclePPTOn (encProd i encBits) encBits finishRaw)
    (finishEq : ∀ a r, finishRaw (a,word (repCode a) r) =
      word (outCode a) <$> (match r with
      | .inl (some (.delivered v)) => payload a v
      | _ => pure (correctionQuiet (mem a) (f5 a)))) :
    WordStage i outCode (correctionPipeline mem f5 status choose deliver output payload) := by
  let q := WordStage.pureWord (Op := Op) (cy := outCode)
    (fun a => correctionQuiet (mem a) (f5 a)) quiet
  let tail := ot.bind (cz := outCode) (fun a r => match r with
      | .inl (some (.delivered v)) => payload a v
      | _ => pure (correctionQuiet (mem a) (f5 a))) finishRaw finishPPT finishEq
  let active := ch.discard (dl.discard tail)
  let w (x : α × List Bool) := if readyWord x then active.run x.1 else q.run x.1
  have hw : IsOraclePPTOn (encProd i encBits) encBits w :=
    IsOraclePPTOn.ite readyPPT (active.ppt.preprocess (ComputableInPolyTime.fst _ _))
      (q.ppt.preprocess (ComputableInPolyTime.fst _ _))
  refine st.bind (cz := outCode) _ w hw fun a r => ?_
  simp only [w,readyEq]
  split
  · exact active.exact a
  · exact q.exact a

section Native

variable {Q : Params} {Sid : Type} [Session Sid] [Nonempty Q.Table]
    (sid : Sid) (w : WordInterface (SimImport Q Sid))
    {card : SimQuery Q Sid → ℕ} (lend : ∀ j, SimLending Q Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W Q Sid)) (limit : ℕ)

/-- Specialization to all four real callable ports of the simulator and the
single actual output-pad read stage. -/
theorem receiver_correction_pipeline_eq (s : ReceiverCore.Memory Q) (m : Q.Flight5) :
    lowerRuntime sid w lend pos limit (sourceCorrection sid s m) =
      correctionPipeline (fun _ : Unit => s) (fun _ => m)
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inr .query)))
        (fun _ => lowerRuntime sid w lend pos limit
          (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.choose (chosen s.r m)))))
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inr .deliver)))
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.query))))
        (fun _ v => (fun t => correctionPayload s m v (table dfltTable t)) <$>
          readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
            (readOrder (receiverOutCells s.r s.ζ m)) []) () := by
  rw [lowered_receiver_correction]
  unfold correctionPipeline
  apply bind_congr
  intro st
  split
  · apply bind_congr
    intro _
    apply bind_congr
    intro _
    apply bind_congr
    intro out
    rcases out with (_ | ⟨v⟩ | _) | _ <;> simp [correctionQuiet,correctionPayload]
  · rfl

end Native

end QromOT.BatchOT.Global.SimQPT
