import EchoOT.BatchOT.Global.M6HonestQPTFirstUpdate

/-! Complete executable first-flight branch of the receiver activation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFirst

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6NetworkPorts
open M6HonestQPTDispatch M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTFrame (FieldWidths firstResult firstResult_exact slice slice_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def recvTapeAt (k : ℕ) (s : Word) : Word :=
  slice s (sender (F k) (T k) (D k)).width (recvCoins (F k) (T k) (D k)).width

theorem recvTapeAt_exact (k : ℕ) (s : OTReal.Local (F k)) :
    recvTapeAt (T := T) (D := D) k (word (localState (F k) (T k) (D k)) s) =
      word (recvCoins (F k) (T k) (D k)) s.r := by
  rw [recvTapeAt,M6HonestQPTFrame.localWord_exact,M6HonestQPTFrame.localWord,
    ← M6HonestQPTFrame.sendWord_exact]
  have h := M6HonestQPTFrame.slice_append (word (sender (F k) (T k) (D k)) s.sender)
    (word (recvCoins (F k) (T k) (D k)) s.r)
    (word (option (choice (F k))) s.choice ++ word (receiverPhase (F k) (D k)) s.receiver)
  simpa only [M6PartyUniform.length_word,List.append_assoc] using h

def activation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (state : Word) : FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  (fun (keys,digest) => firstResult (T k) (D k) state keys digest) <$>
    flight sid R A B k (recvTapeAt (T := T) (D := D) k state)

theorem activation_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (seed : (F k).Seed) (start : Bool) (s : OTReal.Local (F k))
    (h : recvFlight start s = .first) :
    activation sid R A B k (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
          (M6HonestQPTSeed.receiver seed (R.fallback k) start s) := by
  rw [activation,recvTapeAt_exact,flight_exact,Functor.map_map]
  unfold M6HonestQPTSeed.receiver recvWith
  rw [h]
  simp only [bind_pure_comp,ProbOracleComp.simulate_map,Functor.map_map]
  congr 1
  funext out
  obtain ⟨keys,digest⟩ := out
  exact firstResult_exact (T k) (D k) s keys digest

theorem activation_ppt (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {state : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime state input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun x => activation sid R A B (k x) (state x)) := by
  open M6HonestQPTFrame in
  let ha := (sender_width w).comp hk
  open M6HonestQPTFrame in
  have hflight := flight_ppt sid R A B w wa hk (slice_lift hs ha ((recvTape_width w).comp hk))
  open M6HonestQPTFrame in
  let E := encProd input (encProd encBits encBits)
  have h := ComputableInPolyTime.fst input (encProd encBits encBits)
  have hs' := hs.comp h
  have hk' := hk.comp h
  have hu := ComputableInPolyTime.snd input (encProd encBits encBits)
  have hK := (ComputableInPolyTime.fst encBits encBits).comp hu
  have hD := (ComputableInPolyTime.snd encBits encBits).comp hu
  open M6HonestQPTFrame in
  have hmsg := encodeMessage_ppt w hk' (ComputableInPolyTime.const [false,false]) hK
  open M6HonestQPTFrame in
  have hphase := tag_ppt (ComputableInPolyTime.const [true,false]) hD ((phase_width w).comp hk')
  open M6HonestQPTFrame in
  have hof : ComputableInPolyTime (fun k => fromReceiverOff (T k) (D k)) encUnary encUnary :=
    unary_add' (unary_add' (unary_add' (unary_add' (sendTape_width w)
      (M6PartyUniform.width_option (pairs_width w))) (replyState_width w))
        (ComputableInPolyTime.const 1)) (realReply_width w)
  open M6HonestQPTFrame in
  have hstate := put_lift hs' hmsg (hof.comp hk') ((realReply_width w).comp hk')
  open M6HonestQPTFrame in
  have hph : ComputableInPolyTime (fun k => phaseOff (T k) (D k)) encUnary encUnary :=
    unary_add' (unary_add' (sender_width w) (recvTape_width w))
      (M6PartyUniform.width_option (choices_width w))
  open M6HonestQPTFrame in
  exact hflight.map_with (f := fun x (keys,digest) => firstResult (T (k x)) (D (k x)) (state x) keys digest)
    (hmsg.prod (put_lift hstate hphase (hph.comp hk') ((phase_width w).comp hk')))

end EchoOT.BatchOT.Global.M6HonestQPTFirst
