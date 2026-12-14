import QromOT.Efficiency.Simulator.InitWords

/-! # Strict time assembly from encoded field samplers -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open Turing.MultiTapeTM ComputableInPolyTime

def appendDraw (a b : ProbComp (List Bool)) : ProbComp (List Bool) := do
  let x ← a
  let y ← b
  pure (x ++ y)

theorem appendDraw_ppt {α : Type} {i : α ↪ List Bool} {a b : α → ProbComp (List Bool)}
    (ha : IsPPTOn i encBits a) (hb : IsPPTOn i encBits b) :
    IsPPTOn i encBits (fun x => appendDraw (a x) (b x)) := by
  apply IsOraclePPTOn.isPPTOn
  simp only [appendDraw, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]
  apply (ha.isOraclePPTOn (Operation := Empty)).bind_with
  simp only [bind_pure_comp]
  apply (hb.isOraclePPTOn (Operation := Empty) |>.preprocess (fst i encBits)).map_with
  exact bitsAppend ((snd i encBits).comp (fst _ _)) (snd _ _)

theorem appendDraw_assoc (a b c : ProbComp (List Bool)) :
    appendDraw (appendDraw a b) c = appendDraw a (appendDraw b c) := by
  simp only [appendDraw, bind_assoc, pure_bind, List.append_assoc]

variable {P : Params}

/-- Same independent tape law as receiverDraw, in the order of the state layout. -/
def receiverDrawPacked (r : ProbComp (P.Row → P.L)) (η : ProbComp P.Salt)
    (d : ProbComp P.Offset) (e : ProbComp (P.Row → P.EncCoins)) (h : ProbComp (BitVec P.wb))
    (o : ProbComp (Fin P.n → P.M)) (ζ : ProbComp P.OutSalt) : ProbComp (ReceiverRuntime.Memory P) := do
  let r ← r
  let η ← η
  let d₀ ← d
  let d₁ ← d
  let e ← e
  let ζ ← ζ
  let h ← h
  let o ← o
  pure (receiverInitial r η d₀ d₁ e h o ζ)

theorem eval_receiverDrawPacked (r : ProbComp (P.Row → P.L)) (η : ProbComp P.Salt)
    (d : ProbComp P.Offset) (e : ProbComp (P.Row → P.EncCoins)) (h : ProbComp (BitVec P.wb))
    (o : ProbComp (Fin P.n → P.M)) (ζ : ProbComp P.OutSalt) :
    (receiverDrawPacked r η d e h o ζ).eval = (receiverDraw r η d e h o ζ).eval := by
  simp only [receiverDrawPacked, receiverDraw, ProbComp.eval_bind, ProbComp.eval_pure]
  simp only [PMF.bind_comm ζ.eval h.eval, PMF.bind_comm ζ.eval o.eval]

theorem encoded_receiverDrawPacked (T : TapeFields P) (D : Fields P)
    (r : ProbComp (P.Row → P.L)) (η : ProbComp P.Salt)
    (d : ProbComp P.Offset) (e : ProbComp (P.Row → P.EncCoins)) (h : ProbComp (BitVec P.wb))
    (o : ProbComp (Fin P.n → P.M)) (ζ : ProbComp P.OutSalt) :
    word (receiverMemory P T D) <$> receiverDrawPacked r η d e h o ζ =
      (appendDraw (word (rows P P.labCode) <$> r) <|
      appendDraw (word P.saltCode <$> η) <|
      appendDraw (word P.offsetCode <$> d) <|
      appendDraw (word P.offsetCode <$> d) <|
      appendDraw (word (rows P T.encryption) <$> e) <|
      appendDraw (word P.outSaltCode <$> ζ) <|
      appendDraw (word (digestCode P) <$> h) <|
      appendDraw (word (output P D) <$> o) (pure (receiverBlank D))) := by
  simp only [receiverDrawPacked, appendDraw, map_bind, map_pure, bind_map_left, pure_bind,
    bind_assoc, word_receiverInitial, List.append_assoc]

/-- Receiver initialization is strict PPT when each encoded tape component
is sampled in strict PPT, allowing a bounded approximate scalar offset draw. -/
theorem receiver_init_ppt {α : Type} {i : α ↪ List Bool}
    (F : α → Params) (T : ∀ a, TapeFields (F a)) (D : ∀ a, Fields (F a))
    (r : ∀ a, ProbComp ((F a).Row → (F a).L))
    (η : ∀ a, ProbComp (F a).Salt) (d : ∀ a, ProbComp (F a).Offset)
    (e : ∀ a, ProbComp ((F a).Row → (F a).EncCoins))
    (h : ∀ a, ProbComp (BitVec (F a).wb)) (o : ∀ a, ProbComp (Fin (F a).n → (F a).M))
    (ζ : ∀ a, ProbComp (F a).OutSalt)
    (hr : IsPPTOn i encBits (fun a => word (rows (F a) (F a).labCode) <$> r a))
    (hη : IsPPTOn i encBits (fun a => word (F a).saltCode <$> η a))
    (hd : IsPPTOn i encBits (fun a => word (F a).offsetCode <$> d a))
    (he : IsPPTOn i encBits (fun a => word (rows (F a) (T a).encryption) <$> e a))
    (hh : IsPPTOn i encBits (fun a => word (digestCode (F a)) <$> h a))
    (ho : IsPPTOn i encBits (fun a => word (output (F a) (D a)) <$> o a))
    (hζ : IsPPTOn i encBits (fun a => word (F a).outSaltCode <$> ζ a))
    (blank : ComputableInPolyTime (fun a => receiverBlank (D a)) i encBits) :
    IsPPTOn i encBits (fun a => word (receiverMemory (F a) (T a) (D a)) <$>
      receiverDrawPacked (r a) (η a) (d a) (e a) (h a) (o a) (ζ a)) := by
  have hb : IsPPTOn i encBits (fun a => pure (receiverBlank (D a))) :=
    blank.isPPTOn
  refine (appendDraw_ppt hr (appendDraw_ppt hη (appendDraw_ppt hd (appendDraw_ppt hd
    (appendDraw_ppt he (appendDraw_ppt hζ (appendDraw_ppt hh (appendDraw_ppt ho hb)))))))).congr ?_
  intro a
  rw [encoded_receiverDrawPacked]

end QromOT.BatchOT.Global.SimQPT
