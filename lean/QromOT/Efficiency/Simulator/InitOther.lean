import QromOT.Efficiency.Simulator.InitPPT

/-! # Other corruption branches of the simulator initializer -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows sendCoins)
open Turing.MultiTapeTM

variable {P : Params}

def senderInitial (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) : SenderRuntime.Memory P :=
  {n,k}

def senderBlank (D : Fields P) : List Bool :=
  word ((senderStage P).prod ((realReply P D).prod (realReply P D))) (.start,none,none)

theorem word_senderInitial (T : TapeFields P) (D : Fields P)
    (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) :
    word (senderMemory P T D) (senderInitial n k) =
      word (nonce P) n ++ word (keyTape P T) k ++ senderBlank D := by
  simp only [senderMemory, senderInitial, senderBlank, word, BitCode.transfer_enc, BitCode.prod_enc,
    List.ofFn_fin_append, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk, List.append_assoc]

def senderDraw (n : ProbComp (FirstNonce P)) (k : ProbComp (P.Row × ZMod 2 → P.KeyCoins)) :
    ProbComp (SenderRuntime.Memory P) := do
  let x ← n
  let y ← k
  pure (senderInitial x y)

theorem encoded_senderDraw (T : TapeFields P) (D : Fields P)
    (n : ProbComp (FirstNonce P)) (k : ProbComp (P.Row × ZMod 2 → P.KeyCoins)) :
    word (senderMemory P T D) <$> senderDraw n k =
      appendDraw (word (nonce P) <$> n) (appendDraw (word (keyTape P T) <$> k) (pure (senderBlank D))) := by
  simp only [senderDraw, appendDraw, map_bind, map_pure, bind_map_left, pure_bind, bind_assoc,
    word_senderInitial, List.append_assoc]

def passiveDraw {H : RowHiding P}
    (n : ProbComp (FirstNonce P)) (s : ProbComp P.Seed) (ab : ProbComp P.OutSeed)
    (sc : ProbComp (SendCoins P)) (tl : ProbComp (P.Row → ZMod 2 → H.Tail))
    (w : ProbComp (P.Check → ZMod 2 → ZMod 2)) : ProbComp (PassiveCoins H) := do
  let n ← n
  let s ← s
  let ab ← ab
  let sc ← sc
  let tl ← tl
  let w ← w
  pure ⟨n,s,ab,sc,tl,w⟩

theorem encoded_passiveDraw (T : TapeFields P) (D : Fields P)
    {H : RowHiding P} (tail : BitCode H.Tail)
    (n : ProbComp (FirstNonce P)) (s : ProbComp P.Seed) (ab : ProbComp P.OutSeed)
    (sc : ProbComp (SendCoins P)) (tl : ProbComp (P.Row → ZMod 2 → H.Tail))
    (w : ProbComp (P.Check → ZMod 2 → ZMod 2)) :
    word (fresh P T D tail) <$> passiveDraw n s ab sc tl w =
      (appendDraw (word (nonce P) <$> n) <|
      appendDraw (word P.seedCode <$> s) <|
      appendDraw (word D.outSeed <$> ab) <|
      appendDraw (word (sendCoins P T) <$> sc) <|
      appendDraw (word (rows P (both tail)) <$> tl) (word (checks P D (both zmod2Code)) <$> w)) := by
  simp only [passiveDraw, appendDraw, map_bind, map_pure, bind_map_left, pure_bind, bind_assoc,
    fresh, word, BitCode.transfer_enc, BitCode.prod_enc, List.ofFn_fin_append,
    Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]

end QromOT.BatchOT.Global.SimQPT
