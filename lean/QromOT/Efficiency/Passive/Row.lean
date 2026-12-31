import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Honest.SenderPacketPPT
import QromOT.Efficiency.Simulator.Explicit.PassiveSparse

/-! # The passive simulator encrypts zeros and replaces both tails -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField HonestQPTAddrWord HonestQPTReadWord HonestQPTOrder HonestQPTSparse HonestQPTRecord
open HonestQPTFirst (rowWord setupAddr setupAddr_exact readLocal readLocal_exact)
open HonestQPTTags (shared)
open HonestQPTFrame (tapeRow tapeRow_exact)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}


open QromOT.BatchOT.Passive QromOT.BatchOTq.Passive Compact Receiver.Rows
open HonestQPTSender
open SimQPT (both)
open private twoWords from QromOT.Efficiency.Honest.RowCipher

variable {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}

abbrev MaskTails (H : ∀ k, RowHiding (F k)) (tl : ∀ k, BitCode (H k).Tail) :=
  Binary (fun k => (F k).rowCtCode) (fun k => both (tl k)) (fun k => (F k).rowCtCode)
    (fun k ct r => hideTails (H k) ct (r 0) (r 1))

private theorem bit0 : word zmod2Code 0 = [false] := by decide
private theorem bit1 : word zmod2Code 1 = [true] := by decide

def row (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k i : ℕ) (tape keys tails : Word) (hist : List Word) : Word :=
  let tk := firstKey (F k) keys i
  let f0 := readLocal sid R k hist (fAddr sid R A B k i keys [false] hist)
  let f1 := readLocal sid R k hist (fAddr sid R A B k i keys [true] hist)
  M.run (k, senderCipher A B k (readLocal sid R k hist (setupAddr (F k) i)) (readLocal sid R k hist (shared (F k)))
    (senderKeys A B k tk f0 f1) (A.zero k) (A.zero k) (tapeOffset (T k) tape false) (tapeOffset (T k) tape true)
    (tapeEnc (T k) tape i), tapeRow (both (tl k)) tails i)

theorem row_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k : ℕ) (c : SendCoins (F k)) (K : (F k).Flight1) (v : (F k).Row → ZMod 2 → (H k).Tail) (i : (F k).Row) (t : List (Entry (F k))) :
    row sid R A B M k ((F k).rowEnum i).val (word (sendCoins (F k) (T k)) c)
      (word (flight1Code (F k)) K) (word (rows (F k) (both (tl k))) v) (t.map (entry sid)) =
        word (F k).rowCtCode ((tailPacket (H k) Finset.univ (table (R.fallback k) t) c K (fun _ _ => 0) v).2.2.2 i) := by
  have h₁ : shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) := addr_exact (F k) .setupShared ()
  dsimp only [row]
  rw [← bit0,← bit1]
  simp only [firstKey_exact,fAddr_exact,setupAddr_exact,h₁,readLocal_exact,tapeRow_exact,
    A.zero_exact,tapeOffset_exact,Bool.false_eq_true,ite_false,ite_true,tapeEnc_exact]
  erw [senderKeys_exact]
  let bank := table (R.fallback k) t
  have he := B.encrypt_exact k (bank.setup i) bank.shared (Sender.key bank K i)
    (fun _ => 0) ((F k).offset c.D₀ c.D₁) (c.enc i)
  have hn : (1 : ZMod 2) ≠ 0 := by decide
  rw [twoWords (F k).labCode,twoWords (F k).offsetCode] at he
  simp only [Params.offset,ite_true,hn,ite_false] at he
  rw [senderCipher,A.labAdd.exact,zero_add]
  erw [he,M.exact]
  simp only [tailPacket,Finset.mem_univ,ite_true]
  rfl

end QromOT.BatchOT.Global.PassiveQPT
