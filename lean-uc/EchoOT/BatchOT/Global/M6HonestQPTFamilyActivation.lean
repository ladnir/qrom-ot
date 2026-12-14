import EchoOT.BatchOT.Global.M6HonestQPTSchedulePPT
import EchoOT.BatchOT.Global.M6HonestQPTPartyPPT

/-! Exact multiplexing of native party and schedule word activations. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFamily

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState M6PartyUniform
open M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTInstall (activeParty)
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTSender (OddWord)
open Turing.MultiTapeTM DepWordInterface
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

def partyActivation (k : ℕ) (C : Finset (Fin 2)) (q s : List Bool) : List Bool × List Bool :=
  if C = {1} then M6HonestQPTParty.senderParty (T k) (D k) q s
  else M6HonestQPTParty.localParty (T k) (D k) (decide (0 ∈ C)) (decide (1 ∈ C)) q s

def scheduleActivation (R : ReadFields F sid) (A : Algebra F D) (G : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (C : Finset (Fin 2)) (q s : List Bool) :
    M6HonestQPTSchedule.Raw :=
  if C = {1} then M6HonestQPTSchedule.senderSchedule sid R A G O I B.seed k q s
  else M6HonestQPTSchedule.localSchedule sid R A G O I B.seed k (decide (0 ∈ C)) (decide (1 ∈ C)) q s

private theorem casesC (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

private theorem asSender (k : ℕ) (C : Finset (Fin 2)) (h : C = {1}) :
    (machine B sid k C).State = ReceiverRealReads.Memory (F k) :=
  (state_eq (F k) sid (B.enc k) (B.key k) k C).trans (ite_eq_left h)

private theorem asLocal (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1}) :
    (machine B sid k C).State = OTReal.Local (F k) :=
  (state_eq (F k) sid (B.enc k) (B.key k) k C).trans (ite_eq_right h)

private theorem encSender (k : ℕ) (C : Finset (Fin 2)) (h : C = {1})
    (s : (machine B sid k C).State) :
    (codec B D T sid k C).enc s = word (sender (F k) (T k) (D k)) (cast (asSender B sid k C h) s) := by
  change word (codeAt (F k) (T k) (D k) C) (cast (state_eq (F k) sid (B.enc k) (B.key k) k C) s) = _
  rw [codeAt,dite_eq_left h]
  change List.ofFn ((sender (F k) (T k) (D k)).enc (cast (ite_eq_left h)
    (cast (state_eq (F k) sid (B.enc k) (B.key k) k C) s))) = _
  rw [cast_cast]
  rfl

set_option maxHeartbeats 1500000 in
private theorem encLocal (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1})
    (s : (machine B sid k C).State) :
    (codec B D T sid k C).enc s = word (localState (F k) (T k) (D k)) (cast (asLocal B sid k C h) s) := by
  change word (codeAt (F k) (T k) (D k) C) (cast (state_eq (F k) sid (B.enc k) (B.key k) k C) s) = _
  rw [codeAt,dite_eq_right h]
  change List.ofFn ((localState (F k) (T k) (D k)).enc (cast (ite_eq_right h)
    (cast (state_eq (F k) sid (B.enc k) (B.key k) k C) s))) = _
  rw [cast_cast]
  rfl

set_option maxHeartbeats 1500000 in
theorem partyActivation_exact (k : ℕ) (C : Finset (Fin 2)) (j : Fin 2 × BatchInput (F k))
    (s : (machine B sid k C).State) :
    partyActivation D T k C (word (partyRequest (F k) (D k)) j) ((codec B D T sid k C).enc s) =
      let out := AuthenticatedReal.partyKernel sid (B.enc k) (B.key k) k C j.1 j.2 s
      (word (partyReply (F k) (D k)) out.1,(codec B D T sid k C).enc out.2) := by
  dsimp only
  by_cases h : C = {1}
  · subst C
    rw [partyActivation,ite_eq_left (rfl : ({1} : Finset (Fin 2)) = {1}),encSender B D T sid k {1} rfl,encSender B D T sid k {1} rfl,
      M6HonestQPTParty.senderParty_exact]
    rfl
  · rw [partyActivation,ite_eq_right h,encLocal B D T sid k C h,encLocal B D T sid k C h,
      M6HonestQPTParty.localParty_exact]
    simp only [AuthenticatedReal.partyKernel,dite_eq_right h,Prod.map_fst,Prod.map_snd]
    refine Prod.ext rfl ?_
    rw [cast_cast]
    rfl

set_option maxHeartbeats 1500000 in
theorem scheduleActivation_exact (R : ReadFields F sid) (A : Algebra F D) (G : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (hR : R.fallback = B.table)
    (k limit : ℕ) (C : Finset (Fin 2)) (q : Schedule (F k)) (s : (machine B sid k C).State) :
    scheduleActivation B D T sid R A G O I k C (word (schedule (F k) (D k)) q)
      ((codec B D T sid k C).enc s) =
      (fun out => (word (realReply (F k) (D k)) out.1,(codec B D T sid k C).enc out.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid (activeParty (.inr q)) limit)
          (M6HonestQPTSeed.scheduleCode sid (B.enc k) (B.key k) k C (B.seed k) (B.table k) q s) := by
  have hh := congrFun hR k
  by_cases h : C = {1}
  · rw [scheduleActivation,ite_eq_left h,encSender B D T sid k C h,M6HonestQPTSchedule.senderSchedule_exact,hh]
    simp only [M6HonestQPTSeed.scheduleCode,dite_eq_left h,ProbOracleComp.simulate_map,Functor.map_map]
    congr 1
    funext out
    simp only [Prod.map_fst,Prod.map_snd,id_eq,encSender B D T sid k C h,cast_cast]
    rfl
  · rw [scheduleActivation,ite_eq_right h,encLocal B D T sid k C h,M6HonestQPTSchedule.localSchedule_exact,hh]
    simp only [M6HonestQPTSeed.scheduleCode,dite_eq_right h,ProbOracleComp.simulate_map,Functor.map_map]
    congr 1
    funext out
    simp only [Prod.map_fst,Prod.map_snd,id_eq,encLocal B D T sid k C h,cast_cast]
    rfl

end EchoOT.BatchOT.Global.M6HonestQPTFamily
