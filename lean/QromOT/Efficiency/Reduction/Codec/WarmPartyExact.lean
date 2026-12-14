import QromOT.Efficiency.Reduction.Codec.WarmParty
import QromOT.Efficiency.Honest.PartyActivation

set_option maxHeartbeats 2200000
namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform HonestQPTFrame HonestQPTParty
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

theorem warmPoll_exact (D : Fields P) (r : RPh P) :
    (if (word (rPhase P D) r).take 3 = tagWord (4 : Fin 6) then
      true :: true :: slice (word (rPhase P D) r) 3 (output P D).width
    else if (word (rPhase P D) r).take 3 = tagWord (5 : Fin 6) then
      true :: false :: List.replicate (output P D).width false
    else List.replicate (partyReply P D).width false) = word (partyReply P D) (outputOf r) := by
  have inj : Function.Injective (tagWord (t := 6)) := by decide
  simp only [warmRPhaseTag,inj.eq_iff]
  cases r <;> try solve | exact noReply_exact D
  case done o =>
    have hh : tagWord (4 : Fin 6) = [false,false,true] := by decide
    have hb : slice (word (rPhase P D) (.done o)) 3 (output P D).width = word (output P D) o := by
      rw [warmRPhase_word,warmRTag,warmRBody,tag,hh]
      simpa only [word_length,show ([false,false,true] : Word).length = 3 from rfl] using slice_append [false,false,true] (word (output P D) o)
        (List.replicate ((rPhase P D).width - 3 - (word (output P D) o).length) false)
    simp only [warmRTag,ite_true,hb,outputOf]
    unfold partyReply
    rw [senderOptionSome,word_transfer]
    change true :: true :: _ = true :: word (option (output P D)) (some o)
    rw [senderOptionSome]
  case aborted =>
    simp only [warmRTag,show (5 : Fin 6) ≠ 4 by decide,ite_false,ite_true,outputOf]
    unfold partyReply
    rw [senderOptionSome,word_transfer]
    change true :: false :: _ = true :: word (option (output P D)) none
    rw [word_option_none,option_width,Nat.add_comm]
    rfl

theorem warmPartyWord_exact (D : Fields P) (s : Warm P) (i : Fin 2) (q : BatchInput P)
    (tab : P.Table) (bindTab : P.BindTable) :
    warmPartyWord D (word (partyRequest P D) (i,q)) (word (honestWarm P D) s) =
      let r := inputP i q (s.attach tab bindTab)
      (word (partyReply P D) r.1,word (honestWarm P D) (Warm.erase r.2)) := by
  rw [warmPartyWord,WarmWords.read_word]
  have hi := index_exact D i q
  change ((word (partyRequest P D) (i,q))).headD false = _ at hi
  rw [hi]
  have hc : (WarmWords.ofWarm D s).choice.headD false = s.σ.isSome := isSomeWord (choice P) s.σ
  have hm : (WarmWords.ofWarm D s).msgs.headD false = s.msgs.isSome := isSomeWord (pairs P D) s.msgs
  have cmd (x : Word) : slice x 1 2 = command x := rfl
  have arg (x : Word) (n : ℕ) : slice x 3 n = argument x n := rfl
  have eraseAttach (t : Warm P) : Warm.erase (t.attach tab bindTab) = t := by cases t; rfl
  have no := noReply_exact D
  change List.replicate (partyReply P D).width false = word (partyReply P D) none at no
  dsimp only
  rw [hc,hm]
  rcases fin_two_cases i with rfl|rfl <;> cases q
  all_goals simp only [show (0 : Fin 2) ≠ 1 by decide,Bool.false_eq_true,decide_false,decide_true,ite_false,ite_true,
    cmd,arg,send_exact,choose_exact,query_exact,
    show tagWord (0 : Fin 3) = [false,false] by decide,
    show tagWord (1 : Fin 3) = [true,false] by decide,
    show tagWord (2 : Fin 3) = [false,true] by decide,no]
  all_goals try solve | change _ = (word (partyReply P D) none,word (honestWarm P D) s); rfl
  case inl.send m =>
    cases h : s.msgs with
    | some m' =>
      simp only [Option.isSome_some,Bool.true_eq_false,and_false,ite_false,inputP,ite_true,Warm.attach,h,Warm.erase]
      rw [← h]
    | none =>
      simp only [Option.isSome_none,and_true,ite_true,← senderOptionSome,inputP,Warm.attach,h,Warm.erase]
      exact congrArg (fun w => (word (partyReply P D) none,w)) (WarmWords.pack_ofWarm D {s with msgs := some m})
  case inr.choose b =>
    have hn : (1 : Fin 2) ≠ 0 := by decide
    cases h : s.σ with
    | some b' =>
      simp only [Option.isSome_some,Bool.true_eq_false,and_false,ite_false,inputP,hn,Warm.attach,h,Warm.erase]
      rw [← h]
      cases s
      rfl
    | none =>
      simp only [Option.isSome_none,and_true,ite_true,← senderOptionSome,inputP,hn,ite_false,Warm.attach,h,Warm.erase]
      exact congrArg (fun w => (word (partyReply P D) none,w)) (WarmWords.pack_ofWarm D {s with σ := some b})
  case inr.query =>
    change _ = (word (partyReply P D) (outputOf s.rph),word (honestWarm P D) s)
    simp only [show ([false,true] : Word) ≠ [true,false] by decide,false_and,ite_false]
    have h := warmPoll_exact D s.rph
    split
    · rename_i ht
      change (word (rPhase P D) s.rph).take 3 = tagWord (4 : Fin 6) at ht
      rw [ite_eq_left ht] at h
      exact congrArg (fun w => (w,word (honestWarm P D) s)) h
    · rename_i ht
      change ¬(word (rPhase P D) s.rph).take 3 = tagWord (4 : Fin 6) at ht
      rw [ite_eq_right ht] at h
      split
      · rename_i hu
        change (word (rPhase P D) s.rph).take 3 = tagWord (5 : Fin 6) at hu
        rw [ite_eq_left hu] at h
        exact congrArg (fun w => (w,word (honestWarm P D) s)) h
      · rename_i hu
        change ¬(word (rPhase P D) s.rph).take 3 = tagWord (5 : Fin 6) at hu
        rw [ite_eq_right hu] at h
        rw [← h]
        exact congrArg (fun w => (w,word (honestWarm P D) s)) no.symm

end QromOT.BatchOT.Global.CertifiedFixedCodec
