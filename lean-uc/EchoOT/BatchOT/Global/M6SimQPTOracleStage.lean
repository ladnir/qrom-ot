import EchoOT.BatchOT.Global.M6SimQPTWordStage
import EchoOT.BatchOT.Global.M6SimQPTRuntimeLower

/-! # Strict oracle stages for the actual native import operation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open M6NetworkPorts

variable {α V J : Type} {i : α ↪ List Bool} {L R : J → Type}
    (w : WordInterface R) {card : J → ℕ} (lend : ∀ j, L j ≃ Fin (card j))
    (pos : α → WirePos V) (limit : α → ℕ) (query : α → J)
    (loan : ∀ a, L (query a) ↪ V)

abbrev oracleRequest (a : α) :=
  encProd encBits (encList encUnary) (w.request (query a), lentPositions (pos a) (lend (query a)) (loan a))

abbrev oracleStageSource (a : α) :=
  qLowerWith w lend (pos a) (limit a)
    (ProbOracleComp.query (spec := QPorts V L R) (.inr ⟨query a,loan a⟩))

variable {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (post : (a : α) → R (query a) → Y a)

/-- Lower a single native import to its encoded request and truncated raw
reply. Only the request, reply limit, and deterministic field decoder need
to be supplied by the protocol implementation. -/
def oracleWordStage
    (hc : ComputableInPolyTime (fun a => Sum.inr (α := DeviceOperation) (w.channel (query a)))
      i (encSum (encFinite DeviceOperation) (encFinite w.Channel)))
    (hr : ComputableInPolyTime (oracleRequest w lend pos query loan) i encBits)
    (hl : ComputableInPolyTime limit i encUnary)
    (hd : ComputableInPolyTime (fun x : α × List Bool =>
      word (code x.1) (post x.1 (w.decodeReply (query x.1) x.2))) (encProd i encBits) encBits) :
    WordStage i code (fun a => post a <$> oracleStageSource w lend pos limit query loan a) where
  run a := (fun raw => word (code a) (post a (w.decodeReply (query a) raw))) <$>
    (List.take (limit a) <$> ProbOracleComp.query
      (spec := fun _ : (DeviceOperation ⊕ w.Channel) × List Bool => List Bool)
      (.inr (w.channel (query a)),oracleRequest w lend pos query loan a))
  ppt := (IsOraclePPTOn.query_take_with hc hr hl).map_with
    (f := fun a raw => word (code a) (post a (w.decodeReply (query a) raw))) hd
  exact a := by
    unfold oracleStageSource oracleRequest
    rw [qLowerWith_query_inr,Functor.map_map,Functor.map_map]
    rfl

end EchoOT.BatchOT.Global.M6SimQPT
