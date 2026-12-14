import EchoOT.BatchOT.Global.M6HonestQPTSenderCommit
import EchoOT.BatchOT.Global.M6HonestQPTPayloadSendPPT

/-! Word activation of the real sender, including input gating and state updates. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTReadWord
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFrame hiding Word
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def responseActivation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k : ℕ) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  responseResult (T k) (D k) s <$>
    response sid R A B O I sf k (tapeFromSender (T k) s) (keysFromInbox (T k) (D k) s)

def payloadActivation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (s : Word) : FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  let c := tapeFromSender (T k) s
  payloadResult (T k) (D k) s <$>
    M6HonestQPTPayload.sendFlight sid R A B k (outSeedFromInbox (T k) (D k) s) (choiceFromInbox (T k) (D k) s)
      (tapeLabels (F k) c) (deltaFromSender (T k) (D k) s) (tapeOutSalt (T k) c) (pairsFromSender (T k) (D k) s)

def activation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k : ℕ) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  let tag := sendFrameKind (T k) (D k) s
  if tag = [true,false] then responseActivation sid R A B O I sf k s
  else if tag = [false,true] then payloadActivation (T := T) sid R A B k s
  else pure (List.replicate (realReply (F k) (D k)).width false,s)

private theorem responseInbox {P : Params} (s : ReceiverRealReads.Memory P) (K : P.Flight1)
    (h : M6HonestQPTDispatch.sendFlight s = .response K) :
    s.fromReceiver = some (.keys K) := by
  unfold M6HonestQPTDispatch.sendFlight at h
  split at h <;> (try split at h) <;> simp_all

private theorem payloadArgs {P : Params} (s : ReceiverRealReads.Memory P) (m : P.Pairs)
    (r : P.Flight4 × P.L) (u : P.Flight5) (h : M6HonestQPTDispatch.sendFlight s = .payload m r u) :
    s.fromReceiver = some (.correction u) ∧ s.sender = some r ∧ s.pairs = some m := by
  unfold M6HonestQPTDispatch.sendFlight at h
  split at h <;> (try split at h) <;> simp_all

theorem activation_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (s : ReceiverRealReads.Memory (F k)) :
    activation sid R A B O I sf k (word (sender (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (sender (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit) (M6HonestQPTSeed.sender (sf k) (R.fallback k) s) := by
  unfold activation M6HonestQPTSeed.sender M6HonestQPTDispatch.sendWith
  rw [sendFrameKind_exact]
  cases h : M6HonestQPTDispatch.sendFlight s with
  | idle =>
    simp [sendTag,ProbOracleComp.simulate_pure,M6PartyUniform.option_none_word,realReply,option_width]
  | response K =>
    have hh := responseInbox s K h
    simp only [sendTag,ite_true]
    rw [responseActivation,tapeFromSender_exact,keysFromInbox_exact _ _ _ _ hh,response_exact sid R A B O I sf k limit]
    simp only [bind_pure_comp,ProbOracleComp.simulate_map,Functor.map_map]
    congr 1
    funext out
    exact responseResult_exact (T k) (D k) s out
  | payload m r u =>
    obtain ⟨hu,hr,hm⟩ := payloadArgs s m r u h
    simp only [sendTag]
    have hn : ([false,true] : Word) ≠ [true,false] := by decide
    rw [ite_eq_right hn]
    simp only [ite_true]
    dsimp only [payloadActivation]
    rw [tapeFromSender_exact,outSeedFromInbox_exact _ _ _ _ hu,choiceFromInbox_exact _ _ _ _ hu,
      tapeLabels_exact,deltaFromSender_exact _ _ _ _ hr,tapeOutSalt_exact,pairsFromSender_exact _ _ _ _ hm,
      M6HonestQPTPayload.sendFlight_exact sid R A B k limit]
    have he : ReceiverRealReads.payload (R.fallback k) s.coins m r u = some <$>
      readValue (R.fallback k) (flight6Reads s.coins r u) (fun _ => ∅)
        (fun t => M6HonestQPTPayload.outputPair k t s.coins m r u) := by
      simp [ReceiverRealReads.payload,readValue,map_bind,Sender.flight6]
    rw [he,bind_map_left,bind_pure_comp]
    simp only [ProbOracleComp.simulate_map,Functor.map_map,Option.elim_some,Option.map_some]
    congr 1
    funext out
    exact payloadResult_exact (T k) (D k) s out

end EchoOT.BatchOT.Global.M6HonestQPTSender
