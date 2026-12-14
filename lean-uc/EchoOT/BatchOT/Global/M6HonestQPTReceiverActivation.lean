import EchoOT.BatchOT.Global.M6HonestQPTCheckActivationPPT
import EchoOT.BatchOT.Global.M6HonestQPTPayloadActivationPPT

/-! Uniform receiver dispatch across all native phases. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTReceiver

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTReadWord M6HonestQPTField M6HonestQPTDispatch M6HonestQPTTags
open M6HonestQPTFrame hiding Word
open M6HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def activation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k : ℕ) (start : Bool) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  let t := recvFrameKind (T k) (D k) start s
  if t = [true,false] then M6HonestQPTFirst.activation sid R A B k s
  else if t = [false,true] then checkActivation sid R A B I sf k s
  else if t = [true,true] then M6HonestQPTPayload.receiverActivation sid R A B k s
  else pure (List.replicate (realReply (F k) (D k)).width false,s)

private theorem checkArgs {P : Params} (s : OTReal.Local P) (start : Bool) (d : BitVec P.wb)
    (f4 : P.Flight4) (σ : P.Choice) (h : recvFlight start s = .check d f4 σ) :
    s.receiver = .checking d ∧ s.sender.fromSender = some (.response f4) ∧ s.choice = some σ := by
  unfold recvFlight at h
  split at h <;> (try split at h) <;> simp_all

private theorem payloadArgs {P : Params} (s : OTReal.Local P) (start : Bool) (lab : P.Row → P.L)
    (f6 : P.Flight6) (σ : P.Choice) (h : recvFlight start s = .payload lab f6 σ) :
    s.receiver = .waiting lab ∧ s.sender.fromSender = some (.payload f6) ∧ s.choice = some σ := by
  unfold recvFlight at h
  split at h <;> (try split at h) <;> simp_all

theorem activation_exact [∀ k, Nonempty (F k).Seed]
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (start : Bool) (s : OTReal.Local (F k)) :
    activation sid R A B I sf k start (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
          (M6HonestQPTSeed.receiver (sf k) (R.fallback k) start s) := by
  unfold activation
  rw [recvFrameKind_exact]
  cases h : recvFlight start s with
  | idle =>
    unfold M6HonestQPTSeed.receiver recvWith
    rw [h]
    simp [recvTag,ProbOracleComp.simulate_pure,M6PartyUniform.option_none_word,realReply,option_width]
  | first =>
    simpa [recvTag] using M6HonestQPTFirst.activation_exact sid R A B k limit (sf k) start s h
  | check d f4 σ =>
    obtain ⟨hd,h4,hc⟩ := checkArgs s start d f4 σ h
    simpa [recvTag] using checkActivation_exact sid R A B I sf k limit start s d f4 σ hd h4 hc
  | payload lab f6 σ =>
    obtain ⟨hl,h6,hc⟩ := payloadArgs s start lab f6 σ h
    simpa [recvTag] using M6HonestQPTPayload.receiverActivation_exact sid R A B k limit
      (sf k) start s lab f6 σ hl h6 hc

theorem activation_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {start : α → Bool} {s : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hst : ComputableInPolyTime start input encBool)
    (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => activation sid R A B I sf (k a) (start a) (s a)) := by
  let cls := recvFrameKind_lift w hk hs hst
  have htest (t : Word) := decide_eq' cls (ComputableInPolyTime.const t)
  have hz := (((bitsReplicate false).comp ((realReply_width w).comp hk)).prod hs).isOraclePPTOn
    (Operation := DeviceOperation ⊕ Bool)
  exact IsOraclePPTOn.ite (htest [true,false]) (M6HonestQPTFirst.activation_ppt sid R A B w wa hk hs)
    (IsOraclePPTOn.ite (htest [false,true]) (checkActivation_lift sid R A B I sf w v wa hf hk hs)
      (IsOraclePPTOn.ite (htest [true,true]) (M6HonestQPTPayload.receiverActivation_lift sid R A B w wa hk hs) hz))

end EchoOT.BatchOT.Global.M6HonestQPTReceiver
