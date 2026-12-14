import EchoOT.BatchOT.Global.M6HonestQPTSenderTape

/-! Per-row address and ciphertext word programs for the real sender response. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTFirst (rowWord setupAddr setupAddr_exact readLocal readLocal_exact)
open M6HonestQPTTags (shared)
open M6HonestQPTFrame (tapeRow tapeRow_exact)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

abbrev OddWord (F : ℕ → Params) (T : ∀ k, TapeFields (F k)) :=
  Unary (fun k => (T k).odd) (fun k => (F k).labCode) (fun _ x => x.val)

def hAddr (P : Params) (K b : Word) (i : ℕ) : Word :=
  addr P .addrH (rowWord P i ++ b ++ firstKey P K i ++ firstPad P K i b)

theorem hAddr_exact (P : Params) (K : P.Flight1) (i : P.Row) (b : ZMod 2) :
    hAddr P (word (flight1Code P) K) (word zmod2Code b) (P.rowEnum i).val =
      addrWord (⟨.addrH,(i,b,(K i).1,(K i).2 b)⟩ : P.Addr) := by
  rw [hAddr,rowWord,rowIndex_exact,firstKey_exact,firstPad_exact]
  exact M6HonestQPTAddrWord.h_exact i b _ _

def fAddr (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k i : ℕ) (K b : Word) (hist : List Word) : Word :=
  let H := B.padOut.run (k,readLocal sid R k hist (hAddr (F k) K b i))
  let z := openedPad A k b (firstPad (F k) K i [false]) (firstPad (F k) K i [true]) H
  addr (F k) .addrF (rowWord (F k) i ++ b ++ z)

private theorem bit0 : word zmod2Code 0 = [false] := by decide
private theorem bit1 : word zmod2Code 1 = [true] := by decide

abbrev openedPoint (P : Params) (K : P.Flight1) (bank : P.Table) (i : P.Row) (b : ZMod 2) : P.Pad :=
  (K i).2 (b+1) + bank.addrH i b (K i).1 ((K i).2 b)

theorem fAddr_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (K : (F k).Flight1) (i : (F k).Row) (b : ZMod 2) (t : List (Entry (F k))) :
    fAddr sid R A B k ((F k).rowEnum i).val (word (flight1Code (F k)) K) (word zmod2Code b)
      (t.map (entry sid)) =
      addrWord (⟨.addrF,(i,b,openedPoint (F k) K (table (R.fallback k) t) i b)⟩ : (F k).Addr) := by
  dsimp only [fAddr]
  rw [← bit0,← bit1]
  simp only [rowWord,rowIndex_exact,hAddr_exact,firstPad_exact,readLocal_exact,B.padOut_exact,openedPad_exact]
  exact M6HonestQPTAddrWord.f_exact i b _

def cipherRow (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k i : ℕ) (tape keys : Word) (hist : List Word) : Word :=
  let tk := firstKey (F k) keys i
  let f0 := readLocal sid R k hist (fAddr sid R A B k i keys [false] hist)
  let f1 := readLocal sid R k hist (fAddr sid R A B k i keys [true] hist)
  senderCipher A B k (readLocal sid R k hist (setupAddr (F k) i)) (readLocal sid R k hist (shared (F k)))
    (senderKeys A B k tk f0 f1) (tapeRow (F k).labCode (tapeLabels (F k) tape) i)
    (O.run (k,tapeOdd (T k) tape)) (tapeOffset (T k) tape false) (tapeOffset (T k) tape true)
    (tapeEnc (T k) tape i)

theorem cipherRow_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k : ℕ) (c : SendCoins (F k)) (K : (F k).Flight1) (i : (F k).Row) (t : List (Entry (F k))) :
    cipherRow sid R A B O k ((F k).rowEnum i).val (word (sendCoins (F k) (T k)) c)
      (word (flight1Code (F k)) K) (t.map (entry sid)) =
        word (F k).rowCtCode ((Sender.packet (table (R.fallback k) t) c K).2.2.2 i) := by
  have h₁ : shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) := addr_exact (F k) .setupShared ()
  dsimp only [cipherRow]
  rw [← bit0,← bit1]
  simp only [firstKey_exact,fAddr_exact,setupAddr_exact,h₁,readLocal_exact,tapeLabels_exact,tapeRow_exact,
    tapeOdd_exact,O.exact,tapeOffset_exact,Bool.false_eq_true,ite_false,ite_true,tapeEnc_exact]
  erw [senderKeys_exact]
  exact senderCipher_exact A B k (table (R.fallback k) t) c K i

end EchoOT.BatchOT.Global.M6HonestQPTSender
