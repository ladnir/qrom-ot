import QromOT.Efficiency.Simulator.KeysPipeline

/-! # Strict keys branch composition with canonical intermediates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact
open CertifiedNetworkPorts Turing.MultiTapeTM ComputableInPolyTime

variable {α Op : Type} [DecidableEq Op] {i : α ↪ List Bool} {P : α → Params}
    (s : (a : α) → ReceiverCore.Memory (P a)) (K : (a : α) → (P a).Flight1)
    (code : (a : α) → BitCode (CorrectionResult (P a)))
    (oppCode : (a : α) → BitCode ((P a).Check → ZMod 2))
    (flightCode : (a : α) → BitCode (P a).Flight4)

abbrev OneWord (α : Type) := α × List Bool
abbrev TwoWords (α : Type) := α × List Bool × List Bool
abbrev oneEnc (i : α ↪ List Bool) := encProd i encBits
abbrev twoEnc (i : α ↪ List Bool) := encProd i (encProd encBits encBits)

variable {first : (a : α) → FunctionOracleComp Op (BitVec (P a).wb)}
    {challenge : (a : α) → BitVec (P a).wb → FunctionOracleComp Op (P a).Seed}
    {opposite : (a : α) → FunctionOracleComp Op ((P a).Check → ZMod 2)}
    {flight : (a : α) → (P a).Seed → ((P a).Check → ZMod 2) → FunctionOracleComp Op (P a).Flight4}
    {install : (a : α) → (P a).Packet → FunctionOracleComp Op Bool}

/-- Assemble the actual keys protocol from the two primitive hash calls,
one independent sampler, the F4 sparse stage, one install, and pure reply
packing. Each stage consumes only its canonical input fields. -/
def keysPipelineStage
    (f : WordStage i (fun a => digestCode (P a)) first)
    (o : WordStage i oppCode opposite)
    (challengeRaw : OneWord α → FunctionOracleComp Op (List Bool))
    (hc : IsOraclePPTOn (oneEnc i) encBits challengeRaw)
    (hcEq : ∀ a d, challengeRaw (a,word (digestCode (P a)) d) = word (P a).seedCode <$> challenge a d)
    (flightRaw : TwoWords α → FunctionOracleComp Op (List Bool))
    (hg : IsOraclePPTOn (twoEnc i) encBits flightRaw)
    (hgEq : ∀ a ρ b, flightRaw (a,word (P a).seedCode ρ,word (oppCode a) b) =
      word (flightCode a) <$> flight a ρ b)
    (installRaw : OneWord α → FunctionOracleComp Op Bool)
    (hi : IsOraclePPTOn (oneEnc i) encBool installRaw)
    (hiEq : ∀ a p, installRaw (a,word (flightCode a) p) = install a p.1)
    (finish : TwoWords α × Bool → List Bool)
    (hp : ComputableInPolyTime finish (encProd (twoEnc i) encBool) encBits)
    (hpEq : ∀ a ρ p ok,
      finish ((a,word (P a).seedCode ρ,word (flightCode a) p),ok) =
        word (code a) (keysResult (s a) (K a) ρ p ok)) :
    WordStage i code (keysPipeline s K first challenge opposite flight install) := by
  let final (x : TwoWords α) := (fun ok => finish (x,ok)) <$> installRaw (x.1,x.2.2)
  have hfinal : IsOraclePPTOn (twoEnc i) encBits final :=
    (hi.preprocess (prepare := fun x : TwoWords α => (x.1,x.2.2)) (by unfold oneEnc twoEnc; fun_prop)).map_with
      (f := fun x ok => finish (x,ok)) hp
  let afterOpposite (x : TwoWords α) := flightRaw x >>= fun p => final (x.1,x.2.1,p)
  have hafterOpposite : IsOraclePPTOn (twoEnc i) encBits afterOpposite :=
    hg.bind_with (hfinal.preprocess (prepare := fun x : TwoWords α × List Bool => (x.1.1,x.1.2.1,x.2))
      (by unfold twoEnc TwoWords; fun_prop))
  let afterChallenge (x : OneWord α) := o.run x.1 >>= fun b => afterOpposite (x.1,x.2,b)
  have hafterChallenge : IsOraclePPTOn (oneEnc i) encBits afterChallenge :=
    (o.ppt.preprocess (fst i encBits)).bind_with
      (hafterOpposite.preprocess (prepare := fun x : OneWord α × List Bool => (x.1.1,x.1.2,x.2))
        (by unfold twoEnc OneWord; fun_prop))
  let afterFirst (x : OneWord α) := challengeRaw x >>= fun ρ => afterChallenge (x.1,ρ)
  have hafterFirst : IsOraclePPTOn (oneEnc i) encBits afterFirst :=
    hc.bind_with (hafterChallenge.preprocess (prepare := fun x : OneWord α × List Bool => (x.1.1,x.2))
      (by unfold oneEnc OneWord; fun_prop))
  refine f.bind (cz := code) _ afterFirst hafterFirst fun a d => ?_
  simp only [afterFirst,hcEq,bind_map_left,map_bind]
  apply bind_congr
  intro ρ
  simp only [afterChallenge,o.exact,bind_map_left]
  apply bind_congr
  intro b
  simp only [afterOpposite,hgEq,bind_map_left]
  apply bind_congr
  intro p
  simp only [final,hiEq,map_pure,bind_pure_comp]
  exact congrArg (fun g => g <$> install a p.1) (funext (hpEq a ρ p))

end QromOT.BatchOT.Global.SimQPT
