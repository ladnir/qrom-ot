import EchoOT.BatchOT.Global.M6PassiveQPTRow

/-! # Reusing the two adaptive read stages for the simulator's tail packet -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6PassiveQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTFirst (rowWord setupAddr setupAddr_exact readLocal readLocal_exact)
open M6HonestQPTTags (shared)
open M6HonestQPTFrame (tapeRow tapeRow_exact)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}


open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Compact Receiver.Rows
open M6HonestQPTSender
open M6SimQPT (both)
open private twoWords from EchoOT.BatchOT.Global.M6HonestQPTRowCipher

variable {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}


open Cslib.Quantum Cslib.Probability ReceiverHonestProgram
open M6HonestQPTFirst (LocalWidths setupAddr_lift readLocal_lift)
open M6HonestQPTFrame (FieldWidths tapeRow_lift)
open ComputableInPolyTime

variable {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape keys tails : α → Word}
  {hist : α → List Word}

def tailFinish (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k : ℕ) (tape keys tails : Word) (hist : List Word) : Word :=
  tapeSalt (T k) tape ++ tapeOffset (T k) tape false ++ tapeOffset (T k) tape true ++
    ((List.range (Fintype.card (F k).Row)).map (fun i => row sid R A B M k i tape keys tails hist)).flatten

theorem tailFinish_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k : ℕ) (c : SendCoins (F k)) (v : (F k).Row → ZMod 2 → (H k).Tail) (K : (F k).Flight1) (t : List (Entry (F k))) :
    tailFinish sid R A B M k (word (sendCoins (F k) (T k)) c)
      (word (flight1Code (F k)) K) (word (rows (F k) (both (tl k))) v) (t.map (entry sid)) =
      word (packetCode (F k)) (tailPacket (H k) Finset.univ (table (R.fallback k) t) c K (fun _ _ => 0) v) := by
  simp only [tailFinish,tapeSalt_exact,tapeOffset_exact,ite_true,Bool.false_eq_true,ite_false]
  rw [range_map]
  simp only [packetCode,M6PartyUniform.word_prod,tailPacket,List.append_assoc]
  congr 3
  erw [M6SimQPT.packed_vector (F k).rowCtCode]
  congr 1
  apply List.map_congr_left
  intro i _
  change _ = word (F k).rowCtCode ((tailPacket (H k) Finset.univ (table (R.fallback k) t) c K (fun _ _ => 0) v).2.2.2 ((F k).rowEnum.symm i))
  simpa only [Equiv.apply_symm_apply] using row_exact sid R A B M k c K v ((F k).rowEnum.symm i) t

end EchoOT.BatchOT.Global.M6PassiveQPT
