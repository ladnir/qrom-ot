import QromOT.Efficiency.Passive.AdvanceView
import QromOT.Efficiency.Simulator.Explicit.IdealWords

/-! Native lowering of the passive simulator's ideal backdoor calls. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT SimQPTExplicit
open CertifiedSimLower BasisGates
open Turing.MultiTapeTM DepWordInterface

variable {P : Params} {Sid : Type} [Session Sid]

abbrev LowerPorts (P : Params) (Sid : Type) [Session Sid] :=
  QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid)

def lower (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (cap : ℕ) {X : Type}
    (p : ProbOracleComp (PassiveRuntime.Actions P) X) :
    FunctionOracleComp (DeviceOperation ⊕ w.Channel) X :=
  qLowerWith w lend pos cap (ProbOracleComp.simulate (replace load)
    (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid ∅))
      (ProbOracleComp.simulate (AuthenticatedHonest.physical sid ∅) p)))


theorem lower_bind (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (cap : ℕ) {X Y : Type}
    (p : ProbOracleComp (PassiveRuntime.Actions P) X) (f : X → ProbOracleComp (PassiveRuntime.Actions P) Y) :
    lower sid w lend pos cap (p >>= f) = lower sid w lend pos cap p >>= fun a => lower sid w lend pos cap (f a) := by
  simp only [lower,ProbOracleComp.simulate_bind,qLowerWith_bind]


theorem lower_pure (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (cap : ℕ) {X : Type} (x : X) :
    lower sid w lend pos cap (pure x) = pure x := by
  simp only [lower,ProbOracleComp.simulate_pure,qLowerWith_pure]


theorem lower_sample (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (cap : ℕ) {X : Type} (x : ProbComp X) :
    lower sid w lend pos cap (ProbOracleComp.sample x) = ProbOracleComp.sample x := by
  simp only [lower,ProbOracleComp.simulate_sample,qLowerWith_sample]

def backDecode (r : RoutedNetR (OTOutput P.Output) AuthenticatedForward.Reply) : OTBackdoorReply :=
  match r with | .inr (.inl b) => b | _ => .ack

theorem back_stamp (sid : Sid) (b : OTBackdoor) :
    ProbOracleComp.simulate (replace load) (ProbOracleComp.simulate
      (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid ∅))
        (ProbOracleComp.simulate (AuthenticatedHonest.physical sid ∅) (PassiveRuntime.back (P := P) b))) =
      backDecode <$> ProbOracleComp.query (spec := LowerPorts P Sid) (.inr ⟨
        idealQuery (.inr b),idealLoan (.inr b)⟩) := by
  simp only [PassiveRuntime.back,ProbOracleComp.simulate_query,AuthenticatedHonest.physical,
    ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,map_eq_pure_bind,Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight,replace]
  have h : idealLoan (P := P) (Sid := Sid) (.inr b) = Function.Embedding.ofIsEmpty := by
    ext x
    exact isEmptyElim x
  rw [h]
  change _ >>= _ = _ >>= _
  apply bind_congr
  rintro (a | (b | c)) <;> rfl

variable {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem lowerBack_word (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) (b : OTBackdoor) :
    lower sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap
      (PassiveRuntime.back (P := F k) b) =
      networkWord D sid external
        ([true,false] ++ word CertifiedNetworkIdeal.backdoor b) cap
        (fun raw => backDecode (((imported D sid external).atParam k).decodeReply (idealQuery (.inr b)) raw)) := by
  unfold lower
  rw [back_stamp,qLowerWith_map,qLowerWith_query_inr,ideal_loan_positions]
  unfold networkWord
  simp only [Functor.map_map]
  cases b <;> rfl

theorem ready_back (sender : Bool) (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) :
    SimQPT.readiness sender <$> lower sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos cap (PassiveRuntime.back (P := F k) .query) =
    networkWord D sid external [true,false,false,false] cap (routedReady sender) := by
  rw [lowerBack_word]
  unfold networkWord
  rw [Functor.map_map]
  congr 1
  funext raw
  dsimp only [Function.comp_apply]
  rw [routedReady_exact D sid external sender k]
  generalize ((imported D sid external).atParam k).decodeReply (idealQuery (.inr .query)) (raw.take cap) = ans
  cases sender <;> rcases ans with a | (b | c) <;> first | rfl | cases b <;> rfl

theorem deliver_back (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) :
    (fun _ => ()) <$> lower sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos cap (PassiveRuntime.back (P := F k) .deliver) =
    networkWord D sid external [true,false,true,false] cap (fun _ => ()) := by
  rw [lowerBack_word]
  simp only [networkWord,Functor.map_map]
  rfl

end QromOT.BatchOT.Global.PassiveQPTAdvance
