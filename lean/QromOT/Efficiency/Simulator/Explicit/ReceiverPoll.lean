import QromOT.Efficiency.Simulator.Explicit.IdealPPT
import QromOT.Efficiency.Execution.PartyUniform

/-! # Receiver choose, delivery and output requests in the native schedule -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev receiverOutput {P : Params} : Receiver.Sim.FRep P → Option (OTOutput P.Output)
  | .inl out => out
  | .inr _ => none

def canonicalReceiverOutput (k : ℕ) (raw : List Bool) : List Bool :=
  word (partyReply (F k) (D k))
    (if raw.headD false then none else readWord (partyReply (F k) (D k)) none raw.tail)

theorem receiver_deliver_unit (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ) :
    (fun _ => ()) <$> lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inr .deliver)) =
    networkWord D sid external [true,false,true,false] limit (fun _ => ()) := by
  rw [lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,Functor.map_map,Functor.map_map]
  rfl

theorem receiver_choose_unit (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (u : (F k).Choice) :
    (fun _ => ()) <$> lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.choose u))) =
    networkWord D sid external (false :: word (partyRequest (F k) (D k)) (1,.choose u)) limit (fun _ => ()) := by
  rw [lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,Functor.map_map,Functor.map_map]
  rfl

theorem receiver_poll_word (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ) :
    (fun r => word (partyReply (F k) (D k)) (receiverOutput r)) <$>
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.query))) =
    networkWord D sid external (false :: word (partyRequest (F k) (D k)) (1,.query)) limit
      (canonicalReceiverOutput D k) := by
  rw [lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,Functor.map_map,Functor.map_map]
  exact congrArg (fun f => f <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord (false :: word (partyRequest (F k) (D k)) (1,.query))))
      (funext fun raw => by
        cases h : raw.take limit with
        | nil => rfl
        | cons b xs =>
          cases b
          · rfl
          · cases xs with
            | nil => rfl
            | cons b ys => cases b <;> rfl)

theorem canonicalReceiverOutput_ppt (wn : Count F) (wm : MessageWidth F D) (vm : MessageValidation F D) :
    ComputableInPolyTime (fun x : ℕ × List Bool => canonicalReceiverOutput D x.1 x.2)
      (encProd encUnary encBits) encBits := by
  let s := snd encUnary encBits
  let k := fst encUnary encBits
  have hh : ComputableInPolyTime (fun x : ℕ × List Bool => x.2.headD false) (encProd encUnary encBits) encBool := (headD false).comp s
  have hd := (ComputableInPolyTime.tail (encA := encBool)).comp s
  have hn := defaultReply_ppt F D wn wm
  have ha := normalize_ppt (fun j => partyReply (F j) (D j)) (fun _ => none)
    (valid_partyReply F D wn wm vm) hn
  have h := hh.ite (hn.comp k) (ha.comp (k.prod hd))
  exact h.of_enc_eq fun x => by
    cases he : x.2.headD false <;> simp only [canonicalReceiverOutput,Function.comp_def,he,
      Bool.false_eq_true,ite_false,ite_true]

end QromOT.BatchOT.Global.SimQPTExplicit
