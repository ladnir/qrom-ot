import QromOT.Efficiency.Honest.MixRows
import QromOT.Efficiency.Honest.FinishFields
import QromOT.Efficiency.Reduction.Codec.Slices

/-! Per-position programs of the honest receiver's payload flight. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTPayload

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTFrame (slice tapeRow tapeRow_exact FieldWidths)
open HonestQPTAddrWord HonestQPTReadWord HonestQPTField
open HonestQPTFirst (rowWord readLocal readLocal_exact)
open HonestQPTOrder HonestQPTRecord HonestQPTSparse
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def outIndex (P : Params) (j : ℕ) : Word := index (Nat.clog 2 P.n) j

def outAgg (A : Algebra F D) (B : Crypto F D T) (k j : ℕ) (seed labels : Word) : Word :=
  mixRows A k fun i => (B.outRow.run (k,seed,outIndex (F k) j,rowWord (F k) i),
    tapeRow (F k).labCode labels i)

theorem outAgg_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (j : Fin (F k).n)
    (seed : (F k).OutSeed) (labels : (F k).Row → (F k).L) :
    outAgg A B k j.val (word (D k).outSeed seed) (word (rows (F k) (F k).labCode) labels) =
      word (F k).labCode (mix ((F k).outRow seed j) labels) := by
  apply mixRows_exact
  intro i
  simp only [outIndex,outIndex_exact,rowWord,HonestQPTAddrWord.rowIndex_exact,B.outRow_exact,tapeRow_exact]

def choiceBit (c : Word) (j : ℕ) : Word := slice c j 1

theorem choiceBit_exact (P : Params) (σ : P.Choice) (j : Fin P.n) :
    choiceBit (word (choice P) σ) j.val = word zmod2Code (σ j) := by
  have h := CertifiedFixedCodec.slice_vector zmod2Code σ j
  have hw : zmod2Code.width = 1 := rfl
  simpa only [choiceBit,choice,hw,Nat.mul_one] using h

def chosenCipher (P : Params) (D : Fields P) (cipher b : Word) (j : ℕ) : Word :=
  let pair := slice cipher (j * (2 * D.message.width)) (2 * D.message.width)
  CertifiedFixedCodec.selectPair D.message.width pair (branch b)

theorem chosenCipher_exact (P : Params) (D : Fields P) (y : P.Pairs) (j : Fin P.n) (b : ZMod 2) :
    chosenCipher P D (word (pairs P D) y) (word zmod2Code b) j.val = word D.message (y j b) := by
  have h := CertifiedFixedCodec.slice_vector (D.message.pi 2) y j
  change slice (word (pairs P D) y) (j.val * (2 * D.message.width)) (2 * D.message.width) =
    word (D.message.pi 2) (y j) at h
  unfold chosenCipher
  rw [h,branch_word]
  exact CertifiedFixedCodec.selectPair_word D.message (y j) b

def recvAddr (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (seed choice labels salt : Word) : Word :=
  let b := choiceBit choice j
  let y := outAgg A B k j seed labels
  addr (F k) .out (salt ++ outIndex (F k) j ++ xor b (correctionBit A k b y) ++ y)

theorem recvAddr_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (j : Fin (F k).n)
    (r : RecvCoins (F k)) (σ : (F k).Choice) (labels : (F k).Row → (F k).L) (Y : (F k).Flight6) :
    let y := mix ((F k).outRow r.ab j) labels
    recvAddr A B k j.val (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) labels) (word (F k).outSaltCode Y.1) =
      addrWord (⟨.out,(Y.1,j,σ j + (σ j + (F k).π y),y)⟩ : (F k).Addr) := by
  simp only [recvAddr,choiceBit_exact,outAgg_exact,correctionBit_exact,xor_word,
    outIndex,outIndex_exact]
  exact out_exact Y.1 j _ _

def recvOutput (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k j : ℕ) (seed choice labels salt cipher : Word) (hist : List Word) : Word :=
  payloadEntry A B k (chosenCipher (F k) (D k) cipher (choiceBit choice j) j)
    (readLocal sid R k hist (recvAddr A B k j seed choice labels salt))

theorem recvOutput_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (j : Fin (F k).n) (r : RecvCoins (F k))
    (σ : (F k).Choice) (labels : (F k).Row → (F k).L) (Y : (F k).Flight6) (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let y := mix ((F k).outRow r.ab j) labels
    recvOutput sid R A B k j.val (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) labels) (word (F k).outSaltCode Y.1)
      (word (pairs (F k) (D k)) Y.2) (t.map (entry sid)) =
      word (D k).message (Y.2 j (σ j) + bank.out Y.1 j (σ j + (σ j + (F k).π y)) y) := by
  simp only [recvOutput,choiceBit_exact,chosenCipher_exact,recvAddr_exact,readLocal_exact]
  exact receiverPayloadEntry_exact A B k (table (R.fallback k) t) r σ labels Y j

end QromOT.BatchOT.Global.HonestQPTPayload
