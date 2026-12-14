import QromOT.Efficiency.Reduction.Codec.WarmNative
import QromOT.Efficiency.Reduction.Codec.WarmView
import QromOT.Efficiency.Reduction.Codec.WarmCipher
import QromOT.Efficiency.Reduction.Codec.WarmFlight
import QromOT.Efficiency.Reduction.Codec.WarmPhase

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction (Warm)
open HonestQPTField (Algebra)
open HonestQPTState (TapeFields)
open HonestQPTFrame

variable {P : Params}

def warmDrawOpt (draw : ProbComp Word) (slot : Word) : ProbComp Word :=
  if slot.headD false then pure (slot.drop 1) else draw

theorem warmDrawOpt_exact {X : Type} [Fintype X] [Nonempty X] (c : BitCode X) (x : Option X) :
    warmDrawOpt (word c <$> ProbComp.uniform X) (word (option c) x) = word c <$> drawOpt x := by
  unfold warmDrawOpt
  rw [isSomeWord]
  cases x with
  | none => rfl
  | some x =>
    change (pure ((word (option c) (some x)).drop 1) : ProbComp Word) = pure (word c x)
    rw [somePayload]

def warmIdle (D : Fields P) (s : WarmWords) : Word × Word :=
  (List.replicate (option (SimQPT.flight P D)).width false,s.pack)

def warmSetSend (s : WarmWords) (p : Passive.SPh) (out : Word) : Word × Word :=
  (out,{s with sPhase := word sPhase p,sOut := out}.pack)

def warmSetRecv (D : Fields P) (s : WarmWords) (phase : Fin 6) (out : Word) : Word × Word :=
  (out,{s with rPhase := warmRPhasePack D phase [],rOut := out}.pack)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)}

def warmSendWord (A : Algebra F D) (k : ℕ) (drawPairs : ProbComp Word) (s : WarmWords)
    (f : Word) : ProbComp (Word × Word) :=
  let P := F k
  let D := D k
  if s.sPhase = word sPhase .wait1 ∧ warmFlightHas f 0 = true then
    pure (warmSetSend s .wait3 (warmFlightPack D 1 (warmViewDigest D s.view)))
  else if s.sPhase = word sPhase .wait3 ∧ warmFlightHas f 2 = true then
    pure (warmSetSend s .wait5 (warmFlightPack D 3 (warmViewPkt D s.view ++ warmViewTags D s.view)))
  else if s.sPhase = word sPhase .wait5 ∧ warmFlightHas f 4 = true ∧ s.msgs.headD false = true then do
    let pad ← warmDrawOpt drawPairs s.pad
    let corr := slice f (4 + D.outSeed.width) (choice P).width
    let cipher := warmCipherWord A k (s.msgs.drop 1) pad corr
    pure (warmSetSend {s with pad := true :: pad} .done
      (warmFlightPack D 5 (warmViewOutSalt D s.view ++ cipher)))
  else pure (warmIdle D s)

def warmRecvWord (D : Fields P) (drawChoice : ProbComp Word) (s : WarmWords) (f : Word) :
    ProbComp (Word × Word) :=
  if s.rPhase.take 3 = tagWord (1 : Fin 6) ∧ warmFlightHas f 1 = true then
    pure (warmSetRecv D s 2 (warmFlightPack D 2 (warmViewSeed D s.view)))
  else if s.rPhase.take 3 = tagWord (2 : Fin 6) ∧ warmFlightHas f 3 = true ∧ s.choice.headD false = true then do
    let corr ← warmDrawOpt drawChoice s.corr
    let selected := warmXorWord P (s.choice.drop 1) corr
    pure (warmSetRecv D {s with corr := true :: corr} 3
      (warmFlightPack D 4 (warmViewOutSeed D s.view ++ selected)))
  else if s.rPhase.take 3 = tagWord (3 : Fin 6) ∧ warmFlightHas f 5 = true ∧
      s.choice.headD false = true ∧ s.msgs.headD false = true then
    let out := warmSelectWord P D (s.msgs.drop 1) (s.choice.drop 1)
    pure ((warmIdle D s).1,{s with rPhase := warmRPhasePack D 4 out}.pack)
  else pure (warmIdle D s)

def warmDeliverWord (A : Algebra F D) (k : ℕ) (drawPairs drawChoice : ProbComp Word)
    (sender : Bool) (state : Word) : ProbComp (Word × Word) :=
  let s := WarmWords.read (D k) state
  if sender then warmSendWord A k drawPairs s s.rOut
  else if s.rPhase.take 3 = tagWord (0 : Fin 6) then
    pure (warmSetRecv (D k) s 1 (warmFlightPack (D k) 0 (warmViewF1 (D k) s.view)))
  else warmRecvWord (D k) drawChoice s s.sOut

end QromOT.BatchOT.Global.CertifiedFixedCodec
