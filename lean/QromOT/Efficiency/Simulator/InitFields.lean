import QromOT.Efficiency.Simulator.InitPassive

/-! # Primitive tape sampler interfaces for the other simulator branches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows sendCoins)
open Turing.MultiTapeTM

variable {α : Type} {i : α ↪ List Bool}

theorem sender_init_ppt
    (F : α → Params) (T : ∀ a, TapeFields (F a)) (D : ∀ a, Fields (F a))
    (n : ∀ a, ProbComp (FirstNonce (F a)))
    (k : ∀ a, ProbComp ((F a).Row × ZMod 2 → (F a).KeyCoins))
    (hn : IsPPTOn i encBits (fun a => word (nonce (F a)) <$> n a))
    (hk : IsPPTOn i encBits (fun a => word (keyTape (F a) (T a)) <$> k a))
    (blank : ComputableInPolyTime (fun a => senderBlank (D a)) i encBits) :
    IsPPTOn i encBits (fun a => word (senderMemory (F a) (T a) (D a)) <$> senderDraw (n a) (k a)) := by
  have hb : IsPPTOn i encBits (fun a => pure (senderBlank (D a))) := blank.isPPTOn
  refine (appendDraw_ppt hn (appendDraw_ppt hk hb)).congr fun a => ?_
  rw [encoded_senderDraw]

theorem passive_init_ppt
    (F : α → Params) (T : ∀ a, TapeFields (F a)) (D : ∀ a, Fields (F a))
    (H : ∀ a, RowHiding (F a)) (tail : ∀ a, BitCode (H a).Tail)
    (n : ∀ a, ProbComp (FirstNonce (F a))) (s : ∀ a, ProbComp (F a).Seed)
    (ab : ∀ a, ProbComp (F a).OutSeed) (sc : ∀ a, ProbComp (SendCoins (F a)))
    (tl : ∀ a, ProbComp ((F a).Row → ZMod 2 → (H a).Tail))
    (w : ∀ a, ProbComp ((F a).Check → ZMod 2 → ZMod 2))
    (hn : IsPPTOn i encBits (fun a => word (nonce (F a)) <$> n a))
    (hs : IsPPTOn i encBits (fun a => word (F a).seedCode <$> s a))
    (ha : IsPPTOn i encBits (fun a => word (D a).outSeed <$> ab a))
    (hc : IsPPTOn i encBits (fun a => word (sendCoins (F a) (T a)) <$> sc a))
    (ht : IsPPTOn i encBits (fun a => word (rows (F a) (both (tail a))) <$> tl a))
    (hw : IsPPTOn i encBits (fun a => word (checks (F a) (D a) (both zmod2Code)) <$> w a))
    (padding : ComputableInPolyTime (fun a => List.replicate (passivePadding (T a) (D a) (tail a)) false)
      i encBits) :
    IsPPTOn i encBits (fun a => (fun v => word (honestMemory (F a) (T a) (D a) (tail a))
      (PassiveRuntime.Memory.fresh v)) <$> passiveDraw (n a) (s a) (ab a) (sc a) (tl a) (w a)) := by
  apply passive_fresh_ppt F T D H tail _ _ padding
  refine (appendDraw_ppt hn (appendDraw_ppt hs (appendDraw_ppt ha
    (appendDraw_ppt hc (appendDraw_ppt ht hw))))).congr fun a => ?_
  rw [encoded_passiveDraw]

end QromOT.BatchOT.Global.SimQPT
