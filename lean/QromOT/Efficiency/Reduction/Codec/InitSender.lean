import QromOT.Efficiency.Reduction.Codec.SenderRows
import QromOT.Efficiency.Reduction.Codec.SenderWords
import QromOT.Efficiency.Reduction.Codec.Tapes

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open HonestQPTFrame
open SimQPT (nonce packed_vector)
open Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- All copied regions are determined by the three public prefix lengths.
The two selected pad vectors and the first-message vector retain row order. -/
def senderStartWord (P : Params) (T : TapeFields P) (D : Fields P) (w : List Bool) : List Bool :=
  let n := Fintype.card P.Row
  let b := w.take n
  let k := slice w n (n * T.keygen.width)
  let noff := n + n * T.keygen.width
  let nn := slice w noff (nonce P).width
  let rest := w.drop (noff + (nonce P).width)
  let zs := ((List.finRange n).map fun i => noncePad P true b nn i.val).flatten
  let ds := ((List.finRange n).map fun i => noncePad P false b nn i.val).flatten
  let f := ((List.finRange n).map fun i => nonceKeys P nn i.val).flatten
  w ++ (b ++ (k ++ (zs ++ (ds ++ rest)))) ++ (f ++ List.replicate (senderBlankWidth P D) false)

theorem senderStartWord_eq {P : Params} (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) :
    senderStartWord P T D (word (senderCoins P T D) d) =
      word (senderPrefix P T D) (senderStart d) := by
  let n := Fintype.card P.Row
  let b := word (rows P zmod2Code) d.b
  let k := word (rows P T.keygen) d.kc
  let nn := word (nonce P) d.n
  let rest := word P.seedCode d.ρ ++ word D.outSeed d.ab
  have hb : b.length = n := by simp [b,n,word_length,rows,zmod2Code]
  have hk : k.length = n * T.keygen.width := word_length _ _
  have hn : nn.length = (nonce P).width := word_length _ _
  have htake : (b ++ (k ++ (nn ++ rest))).take n = b := by
    rw [← hb,List.take_append_of_le_length le_rfl,List.take_length]
  have hkey : slice (b ++ (k ++ (nn ++ rest))) n (n*T.keygen.width) = k := by
    simpa only [hb,hk,List.append_assoc] using slice_append b k (nn ++ rest)
  have hnonce : slice (b ++ (k ++ (nn ++ rest))) (n + n*T.keygen.width) (nonce P).width = nn := by
    simpa only [hb,hk,hn,List.length_append,List.append_assoc] using slice_append (b ++ k) nn rest
  have hrest : (b ++ (k ++ (nn ++ rest))).drop (n + n*T.keygen.width + (nonce P).width) = rest := by
    have hoff : n + n*T.keygen.width + (nonce P).width = ((b ++ k) ++ nn).length := by
      simp only [List.length_append,hb,hk,hn]
    rw [hoff, ← List.append_assoc, ← List.append_assoc, List.drop_left]
  have hp (z : Bool) :
      ((List.finRange n).map fun i => noncePad P z b nn i.val).flatten =
        word (rows P P.padCode) (fun i =>
          (if z then (d.n i).2.2 else (d.n i).2.1) (d.b i)) := by
    rw [show word (rows P P.padCode) _ = word (P.padCode.pi n)
        (fun i => (if z then (d.n (P.rowEnum.symm i)).2.2 else (d.n (P.rowEnum.symm i)).2.1)
          (d.b (P.rowEnum.symm i))) from rfl, packed_vector]
    congr 1
    apply List.map_congr_left
    intro i _
    exact noncePad_word P d.n d.b z i
  have hf : ((List.finRange n).map fun i => nonceKeys P nn i.val).flatten =
      word (flight1Code P) (firstFlight d.n) := by
    change _ = word ((P.keyCode.prod (P.padCode.pi 2)).pi n) ((firstFlight d.n) ∘ P.rowEnum.symm)
    rw [packed_vector]
    congr 1
    apply List.map_congr_left
    intro i _
    exact nonceKeys_word P d.n i
  unfold senderStartWord senderPrefix senderStart
  rw [word_prod,word_senderMemory_initial,word_senderCoins]
  change _ = (b ++ (k ++ (nn ++ rest))) ++ _
  dsimp only
  rw [htake,hkey,hnonce,hrest,hp,hp,hf]
  simp [b,k,nn,rest,List.append_assoc]

end QromOT.BatchOT.Global.CertifiedFixedCodec
