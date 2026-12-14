import QromOT.Efficiency.Simulator.Explicit.ReplyWords
import QromOT.Efficiency.Simulator.Receiver.WriteWord

/-! # Receiver native ideal calls with a single bounded word query -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SimQPT CertifiedNetworkIdeal CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def networkQueryWord (req : List Bool) : List Bool :=
  encProd encBits (encList encUnary) (req,[])

theorem networkQueryWord_ppt : ComputableInPolyTime networkQueryWord encBits encBits :=
  (ComputableInPolyTime.of_eq (encIn := encProd encBits (encList encUnary)) (encOut := encBits)
    (f := fun x => encProd encBits (encList encUnary) x) fun _ => rfl).comp
      ((id' (encIn := encBits)).prod (const []))

abbrev netChannel : DeviceOperation ⊕ (imported D sid external).Channel :=
  .inr (.inl ())

def networkWord {Y : Type}
    (req : List Bool) (limit : ℕ) (post : List Bool → Y) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) Y :=
  (fun raw => post (raw.take limit)) <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord req)

theorem networkWord_ppt {X Y : Type} {i : X ↪ List Bool} (out : Y ↪ List Bool)
    (request : X → List Bool) (limit : X → ℕ) (post : List Bool → Y)
    (hr : ComputableInPolyTime request i encBits) (hl : ComputableInPolyTime limit i encUnary)
    (hp : ComputableInPolyTime post encBits out) :
    IsOraclePPTOn i out (fun x => networkWord D sid external (request x) (limit x) post) := by
  have h := (IsOraclePPTOn.query_take (netChannel D sid external) (networkQueryWord_ppt.comp hr) hl).map hp
  refine h.of_eq fun x => ?_
  simp only [networkWord,Functor.map_map,Function.comp_def]

theorem receiver_readiness_word (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ) :
    Receiver.Sim.ready <$> lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inr .query)) =
    networkWord D sid external [true,false,false,false] limit (routedReady true) := by
  rw [lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,Functor.map_map,Functor.map_map]
  exact congrArg (fun f => f <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord [true,false,false,false])) (funext fun raw =>
      (routedReady_exact D sid external true k (raw.take limit)).symm)

theorem receiver_install_word (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (p : ReceiverWrite.RequestWrite (F k)) :
    lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (ReceiverRuntime.install (Sid := Sid) p) =
    networkWord D sid external (true :: true :: encList (entryEnc (F k) sid) (AuthenticatedForward.write p))
      limit routedInstall := by
  rw [lowerRuntime_install,qLowerWith_query_inr,Functor.map_map]
  have h : lentPositions pos (importedLend D sid external k (installQuery (Sid := Sid) p))
      (installLoan (Sid := Sid) p) = [] := rfl
  rw [h]
  exact congrArg (fun f => f <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord (true :: true ::
      encList (entryEnc (F k) sid) (AuthenticatedForward.write p)))) (funext fun raw =>
        (routedInstall_exact D sid external k p (raw.take limit)).symm)

end QromOT.BatchOT.Global.SimQPTExplicit
