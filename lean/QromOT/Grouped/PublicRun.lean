import QromOT.Grouped.World
import QromOT.Global.Receiver.IndependentProgramming

/-! # Removing private scratch without restricting the public caller -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {P : Params} {S : Shape P} {Sid W Ref α : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (B : E.Endpoint) (F : Model S Sid B.State)

structure PublicLaw : Prop where
  eval : ∀ c s, ((B.handle (.inr (c,.eval))).run s) = (do
    WriteExecution.evalOn Function.Embedding.inr
      (xorGate ((F.oracle s).answer E.answer E.address.dec))
    return ((),s))
  program : ∀ c ws s, ((B.handle (.inr (c,.program ws))).run s) =
    let b := (F.oracle s).program c ws
    pure (b.1,F.update s b.2)

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem from_classical (hp : E.PublicLaw B F)
    (hc : ∀ (i : _) (e : CL S i ↪ W) s (ρ : Device W Ref),
      B.closedCall W Ref (.inr ⟨.inl i,e⟩) (s,zeroExtend ρ E.Width) =
        (F.classical i s).map (fun y => (y.1,y.2,zeroExtend ρ E.Width)))
    (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    B.run Y ρ = E.play F B.init.eval Y ρ := by
  apply play_eq
  rintro (op | ⟨i | ⟨c,_ | ws⟩,e⟩) ⟨s,d⟩
  · rw [QMachine.closedCall_inl]
    change ((closedHandler W (.inl op) d).map _).map _ =
      (closedHandler (W ⊕ E.RealW) (.inl (op.map Function.Embedding.inl))
        (zeroExtend d (Wires.card E.RealW))).map _
    rw [← ReceiverIndependentProgramming.closedHandler_scratch,PMF.map_comp,PMF.map_comp]
    rfl
  · exact (PMF.map_comp ..).trans (hc i e s d).symm
  · let op : QOp W := ⟨E.Width,e,.unitary (xorGate ((F.oracle s).answer E.answer E.address.dec))⟩
    erw [QMachine.closedCall_inr,hp.eval,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query]
    change ((closedHandler W (.inl op) d).map _).map _ =
      ((closedHandler (W ⊕ E.RealW) (.inl (op.map Function.Embedding.inl))
        (zeroExtend d (Wires.card E.RealW))).bind _).map _
    rw [← ReceiverIndependentProgramming.closedHandler_scratch,PMF.bind_map,PMF.map_bind,PMF.map_comp]
    unfold PMF.map
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    rcases v with ⟨⟨⟩,d'⟩
    dsimp only [Function.comp_apply]
    erw [ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_bind]
    rfl
  · erw [QMachine.closedCall_inr,hp.program,ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure,PMF.pure_map]
    rw [PMF.pure_map]
    rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
