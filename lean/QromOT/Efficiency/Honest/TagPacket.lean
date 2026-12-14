import QromOT.Efficiency.Honest.TagRows

/-! Packed packet fields used by the receiver's confirmation checks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTTags

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField HonestQPTReadWord HonestQPTAddrWord HonestQPTRecord HonestQPTSparse HonestQPTOrder
open HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift slice slice_lift
  recvBit recvBit_exact recvBit_lift recvKey recvKey_exact recvKey_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

private theorem packetWord (p : P.Packet) :
    word (packetCode P) p = word P.saltCode p.1 ++ word P.offsetCode p.2.1 ++ word P.offsetCode p.2.2.1 ++
      word (rows P P.rowCtCode) p.2.2.2 := by
  simp only [packetCode,CertifiedPartyUniform.word_prod,List.append_assoc]
  rfl

def packetSalt (P : Params) (packet : Word) : Word := packet.take P.saltCode.width
def packetOffset (P : Params) (packet bit : Word) : Word :=
  slice packet (P.saltCode.width + if branch bit then P.offsetCode.width else 0) P.offsetCode.width
def packetCt (P : Params) (packet : Word) (i : ℕ) : Word :=
  tapeRow P.rowCtCode (packet.drop (P.saltCode.width + 2*P.offsetCode.width)) i

theorem packetSalt_exact (p : P.Packet) : packetSalt P (word (packetCode P) p) = word P.saltCode p.1 := by
  rw [packetSalt,packetWord,← CertifiedPartyUniform.length_word P.saltCode p.1]
  simp only [List.append_assoc,List.take_left]

theorem packetOffset_exact (p : P.Packet) (b : ZMod 2) :
    packetOffset P (word (packetCode P) p) (word zmod2Code b) =
      word P.offsetCode (P.offset p.2.1 p.2.2.1 b) := by
  rw [packetOffset,packetWord,branch_word]
  by_cases h : b = 1
  · subst b
    have h0 : (1 : ZMod 2) ≠ 0 := by decide
    have he := HonestQPTFrame.slice_append (word P.saltCode p.1 ++ word P.offsetCode p.2.1)
      (word P.offsetCode p.2.2.1) (word (rows P P.rowCtCode) p.2.2.2)
    simpa only [decide_true,ite_true,Params.offset,h0,ite_false,List.append_assoc,List.length_append,
      CertifiedPartyUniform.length_word] using he
  · have hz : b = 0 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b |>.resolve_right h
    subst b
    have h1 : (0 : ZMod 2) ≠ 1 := by decide
    have he := HonestQPTFrame.slice_append (word P.saltCode p.1) (word P.offsetCode p.2.1)
      (word P.offsetCode p.2.2.1 ++ word (rows P P.rowCtCode) p.2.2.2)
    simpa only [h1,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero,Params.offset,ite_true,
      List.append_assoc,CertifiedPartyUniform.length_word] using he

theorem packetCt_exact (p : P.Packet) (i : P.Row) :
    packetCt P (word (packetCode P) p) (P.rowEnum i).val = word P.rowCtCode (p.2.2.2 i) := by
  rw [packetCt,packetWord]
  have h : (word P.saltCode p.1 ++ word P.offsetCode p.2.1 ++ word P.offsetCode p.2.2.1).length =
      P.saltCode.width + 2 * P.offsetCode.width := by
    simp only [List.length_append,CertifiedPartyUniform.length_word]
    omega
  rw [← h,List.drop_left,tapeRow_exact]

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def labelRow (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k i : ℕ) (tape seed packet : Word) (hist : List Word) : Word :=
  let b := recvBit (F k) tape i
  receiverDecodedRow A B k (readLocal sid R k hist (shared (F k))) (recvKey (T k) tape i)
    (packetCt (F k) packet i) b (packetOffset (F k) packet b) (readLocal sid R k hist (tweak (F k) seed))

theorem labelRow_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (i : (F k).Row) (r : RecvCoins (F k)) (seed : (F k).Seed) (p : (F k).Packet)
    (t : List (Entry (F k))) :
    labelRow sid R A B k ((F k).rowEnum i).val
      (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode seed)
      (word (packetCode (F k)) p) (t.map (entry sid)) =
        word (F k).labCode (Receiver.labels (table (R.fallback k) t) r seed p i) := by
  have h₁ : shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) :=
    addr_exact (F k) .setupShared ()
  have h₂ : tweak (F k) (word (F k).seedCode seed) = addrWord (⟨.tweakExp,seed⟩ : (F k).Addr) :=
    addr_exact (F k) .tweakExp seed
  simp only [labelRow, h₁,h₂,recvBit_exact,recvKey_exact,packetCt_exact,packetOffset_exact,readLocal_exact]
  exact receiverDecodedRow_exact A B k (table (R.fallback k) t) r seed p i

end QromOT.BatchOT.Global.HonestQPTTags
