import QromOT.Efficiency.Honest.PartyUpdate

/-! Direct authenticated party activations on the two native state shapes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTParty

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open HonestQPTSchedule (local_append recvFrame)

variable {P : Params}

def noReply (D : Fields P) : Word := List.replicate (partyReply P D).width false

theorem noReply_exact (D : Fields P) : noReply D = word (partyReply P D) none := by
  unfold noReply partyReply
  rw [option_width,CertifiedPartyUniform.option_none_word]

def pollResult (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  if slice s (phaseOff T D) 2 = [true,true] then
    tag [true] (slice s (phaseOff T D + 2) (option (output P D)).width) (partyReply P D).width
  else noReply D

set_option maxHeartbeats 1000000 in
theorem pollResult_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    pollResult T D (word (localState P T D) s) =
      word (partyReply P D) (match s.receiver with | .done o => some o | _ => none) := by
  obtain ⟨ho,hr,_⟩ := choiceFrame T D s
  let pre := word (sender P T D) s.sender ++ word (recvCoins P T D) s.r ++ word (option (choice P)) s.choice
  have hp : pre.length = phaseOff T D := by
    simp only [pre,phaseOff,ho,List.length_append,CertifiedPartyUniform.length_word]
  have hf : word (localState P T D) s = pre ++ word (receiverPhase P D) s.receiver := hr
  rw [pollResult,hf,← hp]
  cases s.receiver with
  | start =>
    have hx : word (receiverPhase P D) FS.ReceiverPhase.start =
        [false,false] ++ List.replicate (BitCode.supWidth (Equiv.refl _) (phaseCodec D)) false := by
      change word (BitCode.tagged (phaseCodec D)) ⟨(0 : Fin 4),()⟩ = _
      rw [CertifiedPartyUniform.word_tagged (A := fun _ => phaseCodec D) 0 0 ()]
      rfl
    simp [hx,slice,noReply_exact]
  | checking d =>
    rw [← checking_word]
    simp [slice,tag,noReply_exact]
  | waiting lab =>
    rw [← waiting_word]
    simp [slice,tag,noReply_exact]
  | done o =>
    have hx : word (receiverPhase P D) (.done o) =
        [true,true] ++ word (phaseCodec D 3) o ++ List.replicate
          (BitCode.supWidth (Equiv.refl _) (phaseCodec D) - (phaseCodec D 3).width) false := by
      change word (BitCode.tagged (phaseCodec D)) ⟨(3 : Fin 4),o⟩ = _
      rw [CertifiedPartyUniform.word_tagged (A := fun _ => phaseCodec D) 0 3 o]
      rfl
    rw [hx]
    have he : slice (pre ++ ([true,true] ++ word (phaseCodec D 3) o ++ List.replicate (BitCode.supWidth (Equiv.refl _) (phaseCodec D) - (phaseCodec D 3).width) false)) pre.length 2 =
        [true,true] := by simp [slice]
    rw [he,ite_eq_left rfl]
    have hh : (phaseCodec D 3).width = (option (output P D)).width := rfl
    rw [← hh]
    have hz := slice_append (pre ++ [true,true]) (word (phaseCodec D 3) o)
      (List.replicate (BitCode.supWidth (Equiv.refl _) (phaseCodec D) - (phaseCodec D 3).width) false)
    rw [List.length_append,CertifiedPartyUniform.length_word] at hz
    simp only [List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add] at hz ⊢
    rw [hz]
    conv_rhs => unfold partyReply
    rw [word_some]
    cases o <;> rfl

def senderParty (T : TapeFields P) (D : Fields P) (q s : Word) : Word × Word :=
  (noReply D,if index q then s else if decide (command q = [false,false]) && openPairs T s then setPairs T D q s else s)

def localParty (T : TapeFields P) (D : Fields P) (c₀ c₁ : Bool)
    (q s : Word) : Word × Word :=
  if index q then
    if c₁ then (noReply D,s)
    else if decide (command q = [true,false]) && openChoice T D s then (noReply D,setChoice T D q s)
    else if command q = [false,true] then (pollResult T D s,s)
    else (noReply D,s)
  else
    if c₀ then (noReply D,s)
    else if decide (command q = [false,false]) && openPairs T s then (noReply D,setPairs T D q s)
    else (noReply D,s)

theorem senderParty_exact (T : TapeFields P) (D : Fields P) (i : Fin 2) (x : BatchInput P)
    (s : ReceiverRealReads.Memory P) :
    senderParty T D (word (partyRequest P D) (i,x)) (word (sender P T D) s) =
      let res := if i ∈ ({1} : Finset (Fin 2)) then (none,s) else ReceiverRealReads.party i x s
      (word (partyReply P D) res.1,word (sender P T D) res.2) := by
  have hp := openPairs_exact T D s []
  simp only [List.append_nil] at hp
  unfold senderParty ReceiverRealReads.party
  rw [index_exact]
  fin_cases i <;> cases x <;> simp [hp,noReply_exact,send_exact,choose_exact,query_exact]
  split
  · rename_i h
    exact ⟨rfl, by simpa only [List.append_nil] using setPairs_exact T D 0 _ s []⟩
  · exact ⟨rfl,rfl⟩

theorem localParty_exact (T : TapeFields P) (D : Fields P) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (s : OTReal.Local P) :
    localParty T D (decide (0 ∈ C)) (decide (1 ∈ C)) (word (partyRequest P D) (i,x))
        (word (localState P T D) s) =
      let res := OTReal.inputs C i x s
      (word (partyReply P D) res.1,word (localState P T D) res.2) := by
  have hp : openPairs T (word (localState P T D) s) = s.sender.pairs.isNone := by
    rw [local_append,openPairs_exact]
  have hput (m : P.Pairs) := setPairs_exact T D 0 m s.sender (recvFrame T D s)
  unfold localParty OTReal.inputs
  rw [index_exact]
  fin_cases i
  · by_cases hc : (0 : Fin 2) ∈ C
    · simp [hc,noReply_exact]
    · cases x <;> simp [hc,hp,noReply_exact,send_exact,choose_exact,query_exact]
      split
      · rw [local_append T D s, hput,local_append]
        rfl
      · rfl
  · by_cases hc : (1 : Fin 2) ∈ C
    · simp [hc,noReply_exact]
    · cases x <;> simp [hc,noReply_exact,send_exact,choose_exact,query_exact,openChoice_exact,
        pollResult_exact]
      · split <;> simp [setChoice_exact]
      · cases s.receiver <;> exact ⟨rfl,rfl⟩

end QromOT.BatchOT.Global.HonestQPTParty
