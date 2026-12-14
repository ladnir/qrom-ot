import QromOT.Efficiency.Honest.PartyWord

/-! Exact helpers for writing one party input and polling the stored receiver result. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTParty

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open HonestQPTSchedule (local_append recvFrame)
open HonestQPTField (branch)

variable {P : Params}

def openPairs (T : TapeFields P) (s : Word) : Bool :=
  !(branch (slice s (pairsOff T) 1))

def openChoice (T : TapeFields P) (D : Fields P) (s : Word) : Bool :=
  !(branch (slice s (choiceOff T D) 1))

def setPairs (T : TapeFields P) (D : Fields P) (q s : Word) : Word :=
  let c := option (pairs P D)
  put s (pairsOff T) c.width (tag [true] (argument q (pairs P D).width) c.width)

def setChoice (T : TapeFields P) (D : Fields P) (q s : Word) : Word :=
  let c := option (choice P)
  put s (choiceOff T D) c.width (tag [true] (argument q (choice P).width) c.width)

theorem openPairs_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (tail : Word) :
    openPairs T (word (sender P T D) s ++ tail) = s.pairs.isNone := by
  obtain ⟨r,hr,_⟩ := pairsFrame T D s tail
  rw [hr]
  cases s.pairs with
  | none => simp [openPairs,branch,slice,pairsOff,word_none,tag,option_width,
      ← CertifiedPartyUniform.length_word (sendCoins P T) s.coins,List.append_assoc]
  | some m =>
    rw [word_some]
    simp [openPairs,branch,slice,pairsOff,tag,
      ← CertifiedPartyUniform.length_word (sendCoins P T) s.coins,List.append_assoc]

theorem openChoice_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    openChoice T D (word (localState P T D) s) = s.choice.isNone := by
  obtain ⟨ho,hr,_⟩ := choiceFrame T D s
  rw [hr,openChoice,← ho]
  cases s.choice with
  | none => simp [branch,slice,word_none,tag,option_width,List.append_assoc]
  | some σ =>
    rw [word_some]
    simp [branch,slice,tag,List.append_assoc]

theorem setPairs_exact (T : TapeFields P) (D : Fields P) (i : Fin 2) (m : P.Pairs)
    (s : ReceiverRealReads.Memory P) (tail : Word) :
    setPairs T D (word (partyRequest P D) (i,.send m)) (word (sender P T D) s ++ tail) =
      word (sender P T D) {s with pairs := some m} ++ tail := by
  obtain ⟨r,hr,hu⟩ := pairsFrame T D s tail
  dsimp only [setPairs]
  rw [(send_exact D i m).2,← word_some,hr,hu, pairsOff,
    ← CertifiedPartyUniform.length_word (sendCoins P T) s.coins,
    ← CertifiedPartyUniform.length_word (option (pairs P D)) s.pairs]
  exact put_exact _ _ _ _

theorem setChoice_exact (T : TapeFields P) (D : Fields P) (i : Fin 2) (σ : P.Choice) (s : OTReal.Local P) :
    setChoice T D (word (partyRequest P D) (i,.choose σ)) (word (localState P T D) s) =
      word (localState P T D) {s with choice := some σ} := by
  obtain ⟨ho,hr,hu⟩ := choiceFrame T D s
  dsimp only [setChoice]
  rw [(choose_exact D i σ).2,← word_some,hr,hu,← ho,
    ← CertifiedPartyUniform.length_word (option (choice P)) s.choice]
  exact put_exact _ _ _ _

end QromOT.BatchOT.Global.HonestQPTParty
