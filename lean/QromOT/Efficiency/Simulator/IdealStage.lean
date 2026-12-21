import QromOT.Efficiency.Simulator.OracleStage
import QromOT.Efficiency.Simulator.StatusWords

/-! # Actual ideal-functionality calls in the corrupt-receiver handler -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Receiver.Sim CertifiedSimLower BasisGates
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} {Sid : Type} [Session Sid]

abbrev idealQuery (q : FQ P) : SimQuery P Sid :=
  .inl (q.map id Sum.inl)

abbrev idealDecode : RoutedNetR (OTOutput P.Output) AuthenticatedForward.Reply → FRep P
  | .inl out => .inl out
  | .inr (.inl out) => .inr out
  | .inr (.inr _) => .inl none

instance idealLendingEmpty (q : FQ P) : IsEmpty (SimLending P Sid (idealQuery q)) := by
  rcases q with ⟨i,x⟩ | j
  · cases x <;> exact (inferInstance : IsEmpty Empty)
  · exact (inferInstance : IsEmpty Empty)

abbrev idealLoan (q : FQ P) : SimLending P Sid (idealQuery q) ↪ ReceiverRuntime.W P Sid :=
  Function.Embedding.ofIsEmpty

theorem receiver_stamp_ideal (sid : Sid) (q : FQ P) :
    stampedRuntime sid {1} (ReceiverRuntime.callIdeal (Sid := Sid) q) =
      idealDecode <$> ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
        (.inr ⟨idealQuery q,idealLoan q⟩) := by
  rcases q with ⟨i,x⟩ | j
  · cases x <;> rfl
  · rfl

variable (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem lowerRuntime_ideal (q : FQ P) :
    lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) q) =
      idealDecode <$> qLowerWith w lend pos limit (ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
        (.inr ⟨idealQuery q,idealLoan q⟩)) := by
  unfold lowerRuntime
  rw [receiver_stamp_ideal, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, qLowerWith_map]
  rfl

theorem ideal_loan_positions (q : FQ P) :
    lentPositions pos (lend (idealQuery q)) (idealLoan q) = [] := by
  apply List.length_eq_zero_iff.mp
  rw [lentPositions,List.length_ofFn]
  apply Nat.eq_zero_of_not_pos
  intro h
  exact isEmptyElim ((lend (idealQuery q)).symm ⟨0,h⟩)

abbrev installQuery (req : ReceiverWrite.RequestWrite P) : SimQuery P Sid :=
  .inl (.inr (.inr (AuthenticatedForward.write req)))

abbrev installLoan (req : ReceiverWrite.RequestWrite P) :
    SimLending P Sid (installQuery req) ↪ ReceiverRuntime.W P Sid :=
  (Function.Embedding.ofIsEmpty : Empty ↪ ReceiverRuntime.W P Sid)

def installDecode : RoutedNetR (OTOutput P.Output) AuthenticatedForward.Reply → Bool
  | .inr (.inr ok) => ok
  | _ => false

theorem receiver_stamp_install (req : ReceiverWrite.RequestWrite P) :
    stampedRuntime sid {1} (ReceiverRuntime.install (Sid := Sid) req) =
      installDecode <$> ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
        (.inr ⟨installQuery req,installLoan req⟩) := by
  unfold stampedRuntime
  rw [AuthenticatedForward.redirect_install]
  simp only [AuthenticatedForward.install, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight, installQuery, installLoan]
  congr 1
  funext x
  rcases x with _ | _ | _ <;> rfl

theorem lowerRuntime_install (req : ReceiverWrite.RequestWrite P) :
    lowerRuntime sid w lend pos limit (ReceiverRuntime.install (Sid := Sid) req) =
      installDecode <$> qLowerWith w lend pos limit (ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
        (.inr ⟨installQuery req,installLoan req⟩)) := by
  unfold lowerRuntime
  rw [receiver_stamp_install, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, qLowerWith_map]
  rfl

end QromOT.BatchOT.Global.SimQPT
