import QromOT.Efficiency.Simulator.InitOther

/-! # Assemble branch samplers on the exact native controller state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedProfile
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid)

variable {P : Params}

def initAt {H : RowHiding P} (passive : ProbComp (PassiveCoins H))
    (sender : ProbComp (SenderRuntime.Memory P)) (receiver : ProbComp (ReceiverRuntime.Memory P))
    (C : Finset (Fin 2)) : ProbComp (StateAt P H C) :=
  if hn : C = ∅ then
    (fun s => cast (ite_eq_left hn).symm (PassiveRuntime.Memory.fresh s)) <$> passive
  else if hs : C = {0} then (cast (by simp [StateAt,hs]) <$> sender)
  else if hr : C = {1} then (cast (by simp [StateAt,hr]) <$> receiver)
  else pure (cast (by simp [StateAt,hn,hs,hr]) ((none,none) : Option (FS.Message P) × Option (FS.Message P)))

def simulatorInit (passive : ∀ k, ProbComp (PassiveCoins (I.hide k)))
    (sender : ∀ k, ProbComp (SenderRuntime.Memory (F k)))
    (receiver : ∀ k, ProbComp (ReceiverRuntime.Memory (F k))) (k j : ℕ) (C : Finset (Fin 2)) :
    ProbComp ((CertifiedProfile.controller I sid k).machine j C).State :=
  cast (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) j C).symm <$>
    initAt (passive k) (sender k) (receiver k) C

variable (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  (passive : ∀ k, ProbComp (PassiveCoins (I.hide k)))
  (sender : ∀ k, ProbComp (SenderRuntime.Memory (F k)))
  (receiver : ∀ k, ProbComp (ReceiverRuntime.Memory (F k)))

theorem init_encoded
    (hs : ∀ k j C, draw.simulator k j C = simulatorInit I sid passive sender receiver k j C)
    (k : ℕ) (C : Finset (Fin 2)) :
    (codec I D sid T tail draw fallback k C).enc <$> draw.simulator k k C =
      word (codeAt (F k) (T k) (D k) (tail k) C) <$> initAt (passive k) (sender k) (receiver k) C := by
  simp only [hs, simulatorInit, Functor.map_map]
  congr 1
  funext s
  change List.ofFn ((codeAt (F k) (T k) (D k) (tail k) C).enc
    (cast (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C)
      (cast (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C).symm s))) = _
  rw [cast_cast]
  rfl

end QromOT.BatchOT.Global.SimQPT
