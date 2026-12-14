import QromOT.Efficiency.Simulator.InitFamily

/-! # Strict PPT for the selected native simulator initializer -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedProfile
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def initWords {H : RowHiding P} (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail)
    (passive : ProbComp (PassiveCoins H)) (sender : ProbComp (SenderRuntime.Memory P))
    (receiver : ProbComp (ReceiverRuntime.Memory P)) (C : Finset (Fin 2)) :
    ProbComp (List Bool) :=
  if C = ∅ then (fun s => word (honestMemory P T D tail) (PassiveRuntime.Memory.fresh s)) <$> passive
  else if C = {0} then word (senderMemory P T D) <$> sender
  else if C = {1} then word (receiverMemory P T D) <$> receiver
  else pure (word (mail P D) (none,none))

theorem word_initAt {H : RowHiding P} (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail)
    (passive : ProbComp (PassiveCoins H)) (sender : ProbComp (SenderRuntime.Memory P))
    (receiver : ProbComp (ReceiverRuntime.Memory P)) (C : Finset (Fin 2)) :
    word (codeAt P T D tail C) <$> initAt passive sender receiver C =
      initWords T D tail passive sender receiver C := by
  by_cases hn : C = ∅
  · simp only [codeAt, initAt, initWords, hn, dite_true, ite_true, Functor.map_map]
    congr 1
    funext s
    change List.ofFn ((honestMemory P T D tail).enc
      (cast (ite_eq_left hn) (cast (ite_eq_left hn).symm (PassiveRuntime.Memory.fresh s)))) = _
    rw [cast_cast]
    rfl
  by_cases hs : C = {0}
  · subst C
    simp only [codeAt, initAt, initWords, hn, dite_false, ite_false, dite_true, ite_true, Functor.map_map]
    rfl
  by_cases hr : C = {1}
  · subst C
    simp only [codeAt, initAt, initWords, hn, hs, dite_false, ite_false, dite_true, ite_true, Functor.map_map]
    rfl
  · simp only [codeAt, initAt, initWords, hn, hs, hr, dite_false, ite_false, map_pure]
    simp only [word, Function.Embedding.coeFn_mk, BitCode.transfer_enc, Equiv.cast_apply,
      cast_cast, cast_eq]

private theorem four_ppt {α : Type} {i : α ↪ List Bool}
    (C : α → Finset (Fin 2)) (hc : ComputableInPolyTime C i (encFinite (Finset (Fin 2))))
    (P S R M : α → ProbComp (List Bool))
    (hp : IsPPTOn i encBits P) (hs : IsPPTOn i encBits S)
    (hr : IsPPTOn i encBits R) (hm : IsPPTOn i encBits M) :
    IsPPTOn i encBits (fun a =>
      if C a = ∅ then P a else if C a = {0} then S a else if C a = {1} then R a else M a) := by
  let branch : Finset (Fin 2) → α → ProbComp (List Bool) := fun c a =>
    if c = ∅ then P a else if c = {0} then S a else if c = {1} then R a else M a
  have hb (c : Finset (Fin 2)) : IsPPTOn i encBits (branch c) := by
    by_cases hn : c = ∅
    · simpa only [branch, hn, ite_true] using hp
    by_cases hs' : c = {0}
    · subst c
      simpa only [branch, hn, ite_false, ite_true] using hs
    by_cases hr' : c = {1}
    · subst c
      simpa only [branch, hn, hs', ite_false, ite_true] using hr
    · simpa only [branch, hn, hs', hr', ite_false] using hm
  exact (IsOraclePPTOn.finite_cases
    (branch := fun c a => ProbOracleComp.sample (branch c a)) hc
    (fun c => (hb c).isOraclePPTOn (Operation := Empty))).isPPTOn

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  (passive : ∀ k, ProbComp (PassiveCoins (I.hide k)))
  (sender : ∀ k, ProbComp (SenderRuntime.Memory (F k)))
  (receiver : ∀ k, ProbComp (ReceiverRuntime.Memory (F k)))

theorem simulator_init_ppt
    (he : ∀ k j C, draw.simulator k j C = simulatorInit I sid passive sender receiver k j C)
    (hp : IsPPTOn (encPPTParam 2) encBits (fun p => (fun s =>
      word (honestMemory (F p.secParam) (T p.secParam) (D p.secParam) (tail p.secParam))
        (PassiveRuntime.Memory.fresh s)) <$> passive p.secParam))
    (hs : IsPPTOn (encPPTParam 2) encBits (fun p =>
      word (senderMemory (F p.secParam) (T p.secParam) (D p.secParam)) <$> sender p.secParam))
    (hr : IsPPTOn (encPPTParam 2) encBits (fun p =>
      word (receiverMemory (F p.secParam) (T p.secParam) (D p.secParam)) <$> receiver p.secParam))
    (hm : ComputableInPolyTime (fun p : PPTParam 2 => word (mail (F p.secParam) (D p.secParam)) (none,none))
      (encPPTParam 2) encBits) :
    InitPPT I D sid T tail draw fallback := by
  have htag : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
      (encPPTParam 2) (encFinite (Finset (Fin 2))) := by fun_prop
  have h : IsPPTOn (encPPTParam 2) encBits (fun p =>
      initWords (T p.secParam) (D p.secParam) (tail p.secParam)
        (passive p.secParam) (sender p.secParam) (receiver p.secParam) p.corrupted) := by
    exact four_ppt _ htag _ _ _ _ hp hs hr hm.isPPTOn
  refine h.congr fun p => ?_
  rw [init_encoded I sid D T tail draw fallback passive sender receiver he, word_initAt]

end QromOT.BatchOT.Global.SimQPT
