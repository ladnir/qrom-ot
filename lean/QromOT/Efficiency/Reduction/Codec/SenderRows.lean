import QromOT.Efficiency.Reduction.Codec.Slices
import QromOT.Efficiency.Reduction.Codec.Defaults

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime
open SimQPT (nonce both)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (P : Params)

abbrev nonceRowWidth := P.keyCode.width + (2 * P.padCode.width + 2 * P.padCode.width)

def nonceRow (w : List Bool) (i : ℕ) : List Bool :=
  slice w (i * nonceRowWidth P) (nonceRowWidth P)

def nonceKeys (w : List Bool) (i : ℕ) : List Bool :=
  (nonceRow P w i).take (P.keyCode.width + 2 * P.padCode.width)

def noncePad (z : Bool) (b w : List Bool) (i : ℕ) : List Bool :=
  let p := P.padCode.width
  let bothPads := slice (nonceRow P w i)
    (P.keyCode.width + (if z then 2*p else 0)) (2*p)
  selectPair p bothPads (decide (slice b i 1 = [true]))

theorem nonceRow_word (d : FirstNonce P) (i : Fin (Fintype.card P.Row)) :
    nonceRow P (word (nonce P) d) i.val =
      word (P.keyCode.prod ((both P.padCode).prod (both P.padCode))) (d (P.rowEnum.symm i)) := by
  exact slice_vector _ (d ∘ P.rowEnum.symm) i

theorem nonceKeys_word (d : FirstNonce P) (i : Fin (Fintype.card P.Row)) :
    nonceKeys P (word (nonce P) d) i.val =
      word (P.keyCode.prod (both P.padCode)) (firstFlight d (P.rowEnum.symm i)) := by
  unfold nonceKeys
  rw [nonceRow_word, word_prod, word_prod, word_prod]
  let r := d (P.rowEnum.symm i)
  have h : (word P.keyCode r.1 ++ word (both P.padCode) r.2.1).length =
      P.keyCode.width + 2 * P.padCode.width := by simp [word_length]
  rw [← List.append_assoc, ← h, List.take_append_of_le_length le_rfl, List.take_length]
  rfl

private theorem zmod2_word (b : ZMod 2) : word zmod2Code b = [decide (b = 1)] := by
  fin_cases b <;> decide

private theorem zmod2_branch (b : ZMod 2) :
    decide ([decide (b = 1)] = [true]) = decide ((ZMod.finEquiv 2).symm b = 1) := by
  fin_cases b <;> decide

theorem noncePad_word (d : FirstNonce P) (b : P.Row → ZMod 2) (z : Bool)
    (i : Fin (Fintype.card P.Row)) :
    noncePad P z (word (HonestQPTState.rows P zmod2Code) b) (word (nonce P) d) i.val =
      word P.padCode ((if z then (d (P.rowEnum.symm i)).2.2 else (d (P.rowEnum.symm i)).2.1)
        (b (P.rowEnum.symm i))) := by
  unfold noncePad
  rw [nonceRow_word]
  have hbit : slice (word (HonestQPTState.rows P zmod2Code) b) i.val 1 =
      word zmod2Code (b (P.rowEnum.symm i)) := by
    change slice (word (zmod2Code.pi (Fintype.card P.Row)) (b ∘ P.rowEnum.symm)) i.val 1 = _
    simpa only [show zmod2Code.width = 1 by rfl, Nat.mul_one, Function.comp_apply] using
      (slice_vector zmod2Code (b ∘ P.rowEnum.symm) i)
  rw [hbit,zmod2_word,word_prod,word_prod]
  let r := d (P.rowEnum.symm i)
  let a := word P.keyCode r.1
  let x := word (both P.padCode) r.2.1
  let y := word (both P.padCode) r.2.2
  have h₀ : a.length = P.keyCode.width := word_length _ _
  have h₁ : x.length = 2 * P.padCode.width := word_length _ _
  have h₂ : y.length = 2 * P.padCode.width := word_length _ _
  have hs : slice (a ++ (x ++ y)) (P.keyCode.width + if z then 2 * P.padCode.width else 0)
      (2 * P.padCode.width) = if z then y else x := by
    cases z
    · simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, h₀, h₁, List.append_assoc] using slice_append a x y
    · simpa only [ite_true, List.length_append, h₀,h₁,h₂, List.append_nil, List.append_assoc]
        using slice_append (a ++ x) y []
  change selectPair _ (slice (a ++ (x ++ y)) _ _) _ = _
  rw [hs]
  let v := if z then r.2.2 else r.2.1
  have he : (if z then y else x) = word (both P.padCode) v := by cases z <;> rfl
  rw [he]
  let j := (ZMod.finEquiv 2).symm (b (P.rowEnum.symm i))
  have hj : (decide ([decide (b (P.rowEnum.symm i) = 1)] = [true])) = decide (j = 1) :=
    zmod2_branch _
  rw [hj]
  exact selectPair_word P.padCode (v ∘ (ZMod.finEquiv 2)) j

end QromOT.BatchOT.Global.CertifiedFixedCodec
