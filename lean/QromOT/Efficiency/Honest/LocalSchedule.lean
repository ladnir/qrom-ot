import QromOT.Efficiency.Honest.SenderSchedule

/-! Authenticated scheduler with both local party frames. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSchedule

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTReadWord HonestQPTField HonestQPTDispatch
open HonestQPTTags (CheckIndex)
open HonestQPTSender (OddWord)
open HonestQPTFrame hiding Word
open HonestQPTInstall (activeParty)
open ReceiverRuntime (Schedule)

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def sendLocal (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k : ℕ) (s : Word) : Raw :=
  let n := (sender (F k) (T k) (D k)).width
  (fun (r,u) => (r,u ++ s.drop n)) <$>
    HonestQPTSender.activation sid R A B O I sf k (s.take n)

theorem sendLocal_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (s : OTReal.Local (F k)) :
    sendLocal sid R A B O I sf k (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) {s with sender := x.2})) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit)
          (HonestQPTSeed.sender (sf k) (R.fallback k) s.sender) := by
  dsimp only [sendLocal]
  rw [sender_prefix_exact,HonestQPTSender.activation_exact,Functor.map_map]
  congr 1
  funext out
  exact Prod.ext rfl (update_sender_exact (T k) (D k) s out.2)

def localSchedule (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (k : ℕ) (c₀ c₁ : Bool) (q s : Word) : Raw :=
  let send := sendLocal sid R A B O I sf k
  let recv := HonestQPTReceiver.activation sid R A B I sf k
  if header q = [false,true] then poll (T k) (D k) (party q) s
  else if header q = [false,false] then
    if party q then
      if c₁ then idle (F k) (D k) s else recv true s
    else if c₀ then idle (F k) (D k) s else send s
  else if party q then
    if c₁ then
      let u := insertMessage (T k) (D k) true q s
      if c₀ then idle (F k) (D k) u else send u
    else idle (F k) (D k) s
  else if c₀ then
    let u := insertMessage (T k) (D k) false q s
    if c₁ then idle (F k) (D k) u else recv false u
  else idle (F k) (D k) s

theorem localSchedule_exact [∀ k, Nonempty (F k).Seed]
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (C : Finset (Fin 2)) (q : Schedule (F k)) (s : OTReal.Local (F k)) :
    localSchedule sid R A B O I sf k (decide (0 ∈ C)) (decide (1 ∈ C)) (word (schedule (F k) (D k)) q)
        (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid (activeParty (.inr q)) limit)
          (HonestQPTSeed.network C (sf k) (R.fallback k) q s) := by
  have hsend (u : OTReal.Local (F k)) := sendLocal_exact sid R A B O I sf k limit u
  have hrecv (start : Bool) (u : OTReal.Local (F k)) :=
    HonestQPTReceiver.activation_exact sid R A B I sf k limit start u
  unfold localSchedule HonestQPTSeed.network localWith localPlan
  cases q with
  | deliver i =>
    rw [(deliver_exact (D k) i).1,(deliver_exact (D k) i).2]
    fin_cases i
    · by_cases h : (0 : Fin 2) ∈ C
      · simp [h,idle,ProbOracleComp.simulate_pure,CertifiedPartyUniform.option_none_word,realReply,option_width]
      · simpa [h,activeParty,bind_pure_comp,ProbOracleComp.simulate_map,Functor.map_map] using hsend s
    · by_cases h : (1 : Fin 2) ∈ C
      · simp [h,idle,ProbOracleComp.simulate_pure,CertifiedPartyUniform.option_none_word,realReply,option_width]
      · simpa [h,activeParty] using hrecv true s
  | read i =>
    rw [(read_exact (D k) i).1,(read_exact (D k) i).2]
    fin_cases i <;> simp [poll,local_append,ProbOracleComp.simulate_pure,readSender_exact,readReceiver_exact]
  | inject i m =>
    rw [(inject_exact (D k) i m).1,(inject_exact (D k) i m).2.1]
    fin_cases i
    · have hput :
          insertMessage (T k) (D k) false (word (schedule (F k) (D k)) (.inject 0 m))
            (word (localState (F k) (T k) (D k)) s) =
            word (localState (F k) (T k) (D k)) {s with sender.fromSender := some m} := by
        simp only [insertMessage,ite_false,Bool.false_eq_true,insert_word,putSender_exact]
      by_cases h₀ : (0 : Fin 2) ∈ C <;> by_cases h₁ : (1 : Fin 2) ∈ C <;>
        simp [h₀,h₁,hput,idle,activeParty,ProbOracleComp.simulate_pure,hrecv,
          CertifiedPartyUniform.option_none_word,realReply,option_width]
    · have hput :
          insertMessage (T k) (D k) true (word (schedule (F k) (D k)) (.inject 1 m))
            (word (localState (F k) (T k) (D k)) s) =
            word (localState (F k) (T k) (D k)) {s with sender.fromReceiver := some m} := by
        simp only [insertMessage,ite_true,insert_word,putInboxReceiver_exact]
      by_cases h₀ : (0 : Fin 2) ∈ C <;> by_cases h₁ : (1 : Fin 2) ∈ C <;>
        simp [h₀,h₁,hput,idle,activeParty,ProbOracleComp.simulate_pure,
          CertifiedPartyUniform.option_none_word,realReply,option_width]
      simpa [bind_pure_comp,ProbOracleComp.simulate_map,Functor.map_map,realReply] using
        hsend {s with sender.fromReceiver := some m}

end QromOT.BatchOT.Global.HonestQPTSchedule
