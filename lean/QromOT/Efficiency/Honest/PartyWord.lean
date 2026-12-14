import QromOT.Efficiency.Honest.SchedulePPT

/-! Word projections and updates for direct sender input and receiver choice. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTParty

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open HonestQPTSchedule (local_append recvFrame)

variable {P : Params}

private def InputFields (P : Params) : Fin 3 → Type := ![P.Pairs,P.Choice,Unit]

private def inputCode (D : Fields P) : (i : Fin 3) → BitCode (InputFields P i) :=
  Fin.cases (pairs P D) (Fin.cases (choice P) (Fin.cases BitCode.unit (fun i => nomatch i)))

def index (s : Word) : Bool := s.headD false
def command (s : Word) : Word := slice s 1 2
def argument (s : Word) (n : ℕ) : Word := slice s 3 n

private theorem index_word (i : Fin 2) : word partyIndex i = [decide (i = 1)] := by
  fin_cases i <;> decide

private theorem requestWord (D : Fields P) (i : Fin 2) (x : BatchInput P) (j : Fin 3)
    (y : InputFields P j)
    (h : word (batchInput P D) x = word (BitCode.tagged (inputCode D)) ⟨j,y⟩) :
    ∃ tail, word (partyRequest P D) (i,x) =
      [decide (i = 1)] ++ CertifiedPartyUniform.tagWord j ++ word (inputCode D j) y ++ tail := by
  rw [partyRequest,CertifiedPartyUniform.word_prod,index_word,h,
    CertifiedPartyUniform.word_tagged (A := fun _ => inputCode D) 0 j y]
  exact ⟨List.replicate (CertifiedPartyUniform.maxWidth (fun _ => inputCode D) 0 - (inputCode D j).width) false,
    by simp only [List.append_assoc]⟩

theorem index_exact (D : Fields P) (i : Fin 2) (x : BatchInput P) :
    index (word (partyRequest P D) (i,x)) = decide (i = 1) := by
  rw [partyRequest,CertifiedPartyUniform.word_prod,index_word]
  rfl

theorem send_exact (D : Fields P) (i : Fin 2) (m : P.Pairs) :
    let w := word (partyRequest P D) (i,.send m)
    command w = [false,false] ∧ argument w (pairs P D).width = word (pairs P D) m := by
  obtain ⟨t,ht⟩ := requestWord D i (.send m) 0 m rfl
  change word (partyRequest P D) (i,.send m) = [decide (i = 1)] ++ CertifiedPartyUniform.tagWord (0 : Fin 3) ++ word (pairs P D) m ++ t at ht
  have h : CertifiedPartyUniform.tagWord (0 : Fin 3) = [false,false] := by decide
  rw [h] at ht
  dsimp only
  rw [ht]
  refine ⟨rfl,?_⟩
  simpa only [argument,List.cons_append,List.nil_append,List.length_cons,List.length_nil,
    CertifiedPartyUniform.length_word, Nat.zero_add] using slice_append [decide (i = 1),false,false] (word (pairs P D) m) t

theorem choose_exact (D : Fields P) (i : Fin 2) (σ : P.Choice) :
    let w := word (partyRequest P D) (i,.choose σ)
    command w = [true,false] ∧ argument w (choice P).width = word (choice P) σ := by
  obtain ⟨t,ht⟩ := requestWord D i (.choose σ) 1 σ rfl
  change word (partyRequest P D) (i,.choose σ) = [decide (i = 1)] ++ CertifiedPartyUniform.tagWord (1 : Fin 3) ++ word (choice P) σ ++ t at ht
  have h : CertifiedPartyUniform.tagWord (1 : Fin 3) = [true,false] := by decide
  rw [h] at ht
  dsimp only
  rw [ht]
  refine ⟨rfl,?_⟩
  simpa only [argument,List.cons_append,List.nil_append,List.length_cons,List.length_nil,
    CertifiedPartyUniform.length_word, Nat.zero_add] using slice_append [decide (i = 1),true,false] (word (choice P) σ) t

theorem query_exact (D : Fields P) (i : Fin 2) :
    command (word (partyRequest P D) (i,.query)) = [false,true] := by
  obtain ⟨t,ht⟩ := requestWord D i .query 2 () rfl
  have h : CertifiedPartyUniform.tagWord (2 : Fin 3) = [false,true] := by decide
  rw [h] at ht
  rw [ht]
  rfl

theorem pairsFrame (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (tail : Word) :
    ∃ rest, word (sender P T D) s ++ tail =
      word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++ rest ∧
    ∀ x, word (sender P T D) {s with pairs := x} ++ tail =
      word (sendCoins P T) s.coins ++ word (option (pairs P D)) x ++ rest := by
  refine ⟨word (replyStateCode D) s.sender ++ [s.sentPayload] ++
    word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver ++ tail, ?_, ?_⟩
  · simp only [sendWord_exact,sendWord,List.append_assoc]
  · intro x
    simp only [sendWord_exact,sendWord,List.append_assoc]

theorem choiceFrame (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    let pre := word (sender P T D) s.sender ++ word (recvCoins P T D) s.r
    let tail := word (receiverPhase P D) s.receiver
    pre.length = choiceOff T D ∧
    word (localState P T D) s = pre ++ word (option (choice P)) s.choice ++ tail ∧
    ∀ x, word (localState P T D) {s with choice := x} = pre ++ word (option (choice P)) x ++ tail := by
  refine ⟨?_,?_,?_⟩
  · simp only [choiceOff,recvTapeOff,List.length_append,CertifiedPartyUniform.length_word]
  · simp only [local_append,recvFrame,List.append_assoc]
  · intro x
    simp only [local_append,recvFrame,List.append_assoc]

end QromOT.BatchOT.Global.HonestQPTParty
