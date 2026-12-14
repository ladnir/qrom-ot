import QromOT.Efficiency.Simulator.Init

/-! # Word assembly for the simulator's sampled receive state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)

variable {P : Params}

def receiverBlank (D : Fields P) : List Bool :=
  let net := option (flight P D)
  word ((receiverStage P D).prod (net.prod (net.prod (option (packetCode P)))))
    (.wait1,none,none,none) ++ word (realReply P D) none

theorem word_receiverInitial (T : TapeFields P) (D : Fields P)
    (r : P.Row → P.L) (η : P.Salt) (d₀ d₁ : P.Offset) (e : P.Row → P.EncCoins)
    (h : BitVec P.wb) (o : Fin P.n → P.M) (ζ : P.OutSalt) :
    word (receiverMemory P T D) (receiverInitial r η d₀ d₁ e h o ζ) =
      word (rows P P.labCode) r ++ word P.saltCode η ++
      word P.offsetCode d₀ ++ word P.offsetCode d₁ ++ word (rows P T.encryption) e ++
      word P.outSaltCode ζ ++ word (digestCode P) h ++ word (output P D) o ++ receiverBlank D := by
  simp only [receiverMemory, receiverCore, receiverCoins, receiverInitial, receiverBlank,
    word, BitCode.transfer_enc, BitCode.prod_enc, List.ofFn_fin_append]
  simp only [Function.Embedding.coeFn_mk, Equiv.coe_fn_mk, List.append_assoc]

end QromOT.BatchOT.Global.SimQPT
