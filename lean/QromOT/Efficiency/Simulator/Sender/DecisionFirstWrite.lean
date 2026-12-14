import QromOT.Efficiency.Simulator.Sender.DecisionFirstGen
import QromOT.Efficiency.Reduction.Codec.SenderRows
import QromOT.Efficiency.Sampling.Nonce

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField
open HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift slice slice_lift)
open CertifiedFixedCodec (nonceRow nonceRowWidth nonceRow_word selectPair selectPair_word)
open HonestQPTAddrWord HonestQPTRecord HonestQPTFirst CertifiedRows CertifiedPartyUniform
open SimQPT (nonce both)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)} {Sid : Type} [Session Sid]

def firstToken (P : Params) (n : Word) (i : ℕ) : Word :=
  (nonceRow P n i).take P.keyCode.width

def firstPadWord (P : Params) (n : Word) (i : ℕ) (out branch : Bool) : Word :=
  let off := P.keyCode.width + if out then 2 * P.padCode.width else 0
  selectPair P.padCode.width (slice (nonceRow P n i) off (2 * P.padCode.width)) branch

def firstKeyWord (P : Params) (ks : Word) (i : ℕ) (b : Bool) : Word :=
  selectPair P.keyCode.width (tapeRow (both P.keyCode) ks i) b

theorem firstToken_exact (P : Params) (n : FirstNonce P) (i : Fin (Fintype.card P.Row)) :
    firstToken P (word (nonce P) n) i.val = word P.keyCode (firstFlight n (P.rowEnum.symm i)).1 := by
  rw [firstToken,nonceRow_word,word_prod,← length_word P.keyCode (n (P.rowEnum.symm i)).1]
  exact List.take_left

theorem firstPadWord_exact (P : Params) (n : FirstNonce P) (i : Fin (Fintype.card P.Row))
    (out : Bool) (a : ZMod 2) :
    firstPadWord P (word (nonce P) n) i.val out (decide (a = 1)) =
      word P.padCode (if out then firstPads n (P.rowEnum.symm i) a else (firstFlight n (P.rowEnum.symm i)).2 a) := by
  unfold firstPadWord
  rw [nonceRow_word,word_prod,word_prod]
  let v := n (P.rowEnum.symm i)
  let x := word P.keyCode v.1
  let y := word (both P.padCode) v.2.1
  let z := word (both P.padCode) v.2.2
  have hx : x.length = P.keyCode.width := length_word P.keyCode v.1
  have hy : y.length = 2 * P.padCode.width := length_word _ _
  have hz : z.length = 2 * P.padCode.width := length_word _ _
  change selectPair P.padCode.width (slice (x ++ (y ++ z)) _ _) _ =
    word P.padCode (if out then v.2.2 a else v.2.1 a)
  have hd : slice (x ++ (y ++ z)) (P.keyCode.width + if out then 2 * P.padCode.width else 0)
      (2 * P.padCode.width) = word (both P.padCode) (if out then v.2.2 else v.2.1) := by
    cases out
    · simpa only [ite_false,Bool.false_eq_true,Nat.add_zero,hx,hy,List.append_assoc] using
        HonestQPTFrame.slice_append x y z
    · simpa only [ite_true,hx,hy,hz,List.length_append,List.append_nil,List.append_assoc] using
        HonestQPTFrame.slice_append (x ++ y) z []
  rw [hd]
  cases out <;> exact selectPair_word _ _ a

theorem firstKeyWord_exact (P : Params) (ks : P.Row → ZMod 2 → P.Key) (i : P.Row) (a : ZMod 2) :
    firstKeyWord P (word (rows P (both P.keyCode)) ks) (P.rowEnum i).val (decide (a = 1)) =
      word P.keyCode (ks i a) := by
  rw [firstKeyWord,tapeRow_exact]
  exact selectPair_word _ _ a

def firstEntryWord (sid : Sid) (w : WriteFields F D) (k i : ℕ) (nonce keys : Word)
    (kind branch : Bool) : Word :=
  let P := F k
  let tok := firstToken P nonce i
  let id := rowWord P i
  let pad := firstPadWord P nonce i true branch
  let fields := if kind then id ++ [branch] ++ pad
    else id ++ [branch] ++ tok ++ firstPadWord P nonce i false branch
  let a := place sid .main (GlobalLayout.addressBits P Sid) (addr P (if kind then .addrF else .addrH) fields)
  let value := if kind then w.f.run (k,w.alg.keySub.run (k,firstKeyWord P keys i branch,tok))
    else w.h.run (k,w.alg.padAdd.run (k,pad,firstPadWord P nonce i false (!branch)))
  Encoding.delimit (a ++ value ++ List.replicate (GlobalLayout.answerBits P - P.w) false)

def firstInstallWord (sid : Sid) (w : WriteFields F D) (k : ℕ) (nonce keys : Word) : Word :=
  let entries (kind branch : Bool) :=
    ((List.range (Fintype.card (F k).Row)).map (fun i => firstEntryWord sid w k i nonce keys kind branch)).flatten
  (entries false false ++ entries false true) ++ (entries true false ++ entries true true)

end QromOT.BatchOT.Global.SimQPTExplicit
