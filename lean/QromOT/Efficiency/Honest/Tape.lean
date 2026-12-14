import QromOT.Efficiency.Honest.Index

/-! Random-access word views of the actual receiver tape. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def tapeRow {X : Type} (c : BitCode X) (w : Word) (j : ℕ) : Word :=
  slice w (j*c.width) c.width

theorem tapeRow_exact {X : Type} (c : BitCode X) (v : P.Row → X) (i : P.Row) :
    tapeRow c (word (rows P c) v) (P.rowEnum i).val = word c (v i) := by
  let u := fun j => c.enc (v (P.rowEnum.symm j))
  change blockAt c.width (List.ofFn (BitCode.unblock u)) (P.rowEnum i).val = List.ofFn (c.enc (v i))
  rw [← ofFn_block _ (P.rowEnum i),BitCode.block_unblock]
  simp only [u,Equiv.symm_apply_apply]

def recvTapeWord (T : TapeFields P) (D : Fields P) (r : RecvCoins P) : Word :=
  word (rows P zmod2Code) r.b ++ word (rows P T.keygen) r.key ++
  word (rows P P.padCode) r.z ++ word (rows P P.padCode) r.d ++
    word P.seedCode r.ρ ++ word D.outSeed r.ab

theorem recvTapeWord_exact (T : TapeFields P) (D : Fields P) (r : RecvCoins P) :
    word (recvCoins P T D) r = recvTapeWord T D r := by
  change word ((rows P zmod2Code).prod ((rows P T.keygen).prod ((rows P P.padCode).prod
    ((rows P P.padCode).prod (P.seedCode.prod D.outSeed))))) (r.b,r.key,r.z,r.d,r.ρ,r.ab) = _
  simp only [CertifiedPartyUniform.word_prod,recvTapeWord,List.append_assoc]

def recvBit (P : Params) (tape : Word) (j : ℕ) : Word :=
  tapeRow zmod2Code (tape.take (rows P zmod2Code).width) j

def recvKey (T : TapeFields P) (tape : Word) (j : ℕ) : Word :=
  let off := (rows P zmod2Code).width
  tapeRow T.keygen (slice tape off (rows P T.keygen).width) j

def recvPad (T : TapeFields P) (tape : Word) (j : ℕ) (other : Bool) : Word :=
  let off := (rows P zmod2Code).width + (rows P T.keygen).width +
    if other then (rows P P.padCode).width else 0
  tapeRow P.padCode (slice tape off (rows P P.padCode).width) j

def recvBitOff (P : Params) : ℕ := (rows P zmod2Code).width

theorem recvBit_exact (T : TapeFields P) (D : Fields P) (r : RecvCoins P) (i : P.Row) :
    recvBit P (word (recvCoins P T D) r) (P.rowEnum i).val = word zmod2Code (r.b i) := by
  unfold recvBit
  rw [recvTapeWord_exact]
  have h : (word (rows P zmod2Code) r.b).length = (rows P zmod2Code).width := List.length_ofFn
  rw [← h]
  simp only [recvTapeWord,List.append_assoc,List.take_left,tapeRow_exact]

theorem recvKey_exact (T : TapeFields P) (D : Fields P) (r : RecvCoins P) (i : P.Row) :
    recvKey T (word (recvCoins P T D) r) (P.rowEnum i).val = word T.keygen (r.key i) := by
  unfold recvKey
  dsimp only
  rw [recvTapeWord_exact]
  have h := slice_append (word (rows P zmod2Code) r.b) (word (rows P T.keygen) r.key)
    (word (rows P P.padCode) r.z ++ word (rows P P.padCode) r.d ++ word P.seedCode r.ρ ++ word D.outSeed r.ab)
  rw [show slice (recvTapeWord T D r) (rows P zmod2Code).width (rows P T.keygen).width =
    word (rows P T.keygen) r.key by
      simpa only [recvTapeWord,List.append_assoc,CertifiedPartyUniform.length_word] using h, tapeRow_exact]

theorem recvPad_exact (T : TapeFields P) (D : Fields P) (r : RecvCoins P) (i : P.Row) (other : Bool) :
    recvPad T (word (recvCoins P T D) r) (P.rowEnum i).val other =
      word P.padCode (if other then r.d i else r.z i) := by
  unfold recvPad
  rw [recvTapeWord_exact]
  cases other
  · have h := slice_append (word (rows P zmod2Code) r.b ++ word (rows P T.keygen) r.key)
      (word (rows P P.padCode) r.z) (word (rows P P.padCode) r.d ++ word P.seedCode r.ρ ++ word D.outSeed r.ab)
    have h' : slice (recvTapeWord T D r)
        ((rows P zmod2Code).width + (rows P T.keygen).width) (rows P P.padCode).width =
        word (rows P P.padCode) r.z := by
      simpa only [recvTapeWord,List.append_assoc,List.length_append,CertifiedPartyUniform.length_word] using h
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,h',tapeRow_exact]
  · have h := slice_append (word (rows P zmod2Code) r.b ++ word (rows P T.keygen) r.key ++ word (rows P P.padCode) r.z)
      (word (rows P P.padCode) r.d) (word P.seedCode r.ρ ++ word D.outSeed r.ab)
    have h' : slice (recvTapeWord T D r)
        ((rows P zmod2Code).width + (rows P T.keygen).width + (rows P P.padCode).width)
        (rows P P.padCode).width = word (rows P P.padCode) r.d := by
      simpa only [recvTapeWord,List.append_assoc,List.length_append,CertifiedPartyUniform.length_word,Nat.add_assoc] using h
    simp only [ite_true,h',tapeRow_exact]

end QromOT.BatchOT.Global.HonestQPTFrame
