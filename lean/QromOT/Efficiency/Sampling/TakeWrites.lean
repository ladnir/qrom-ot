import QromOT.Efficiency.Sampling.Retain
import QromOT.Efficiency.Reduction.Codec.Defaults

/-! # Reading the effective private writes after preparing a passive state -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact.PassiveReduction Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open SimQPT (nonce both)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {P : Params} {H : RowHiding P}

theorem word_sum_inr {A B : Type} (a : BitCode A) (b : BitCode B) (x : B) :
    word (sumCode a b) (.inr x) =
      [true] ++ word b x ++ List.replicate (max a.width b.width - b.width) false := by
  change List.ofFn (Fin.append (BitCode.natBits (BitCode.tagWidth 2) 1)
    (BitCode.padBits _ (b.enc x))) = _
  rw [List.ofFn_fin_append, CertifiedPartyUniform.ofFn_padBits]
  · simp only [List.append_assoc, word, Function.Embedding.coeFn_mk]
    congr 3
    simp [BitCode.supWidth, Fin.univ_succ]
    rfl
  · simp [BitCode.supWidth, Fin.univ_succ]
    exact Or.inr (le_refl _)

def takeWrites (pre kc keys total : ℕ) (ch st : List Bool) :=
  let data := st.drop 1
  if st.take 1 = [true] then data.take total
  else data.take pre ++ ((data.drop pre).drop kc).take keys ++ ch

theorem takeWrites_eq (T : TapeFields P) (D : Fields P)
    (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (t : P.Table) (b : P.BindTable) (ch : CorruptSender.Lattice.Challenge P)
    (st : State H) :
    takeWrites ((nonce P).width + (rows P zmod2Code).width) (rows P T.keygen).width
      (rows P (both P.keyCode)).width (honestWrites P matrix).width
      (word (challenge P matrix) ch) (word (honestInner P T D tail matrix) st) =
    word (honestWrites P matrix) (readyValue H t b ch st).1 := by
  rcases st with u|⟨w,m⟩
  · simp only [takeWrites,honestInner,word_sum_inl,readyValue,List.nil_append,
      List.cons_append,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      List.cons.injEq,Bool.false_eq_true,false_and,ite_false,honestCoins,honestWrites,
      CertifiedFixedCodec.word_transfer,Equiv.coe_fn_mk,CertifiedFixedCodec.word_prod,List.append_assoc]
    rw [← length_word (nonce P) u.n,← length_word (rows P zmod2Code) u.b,
      ← length_word (rows P T.keygen) u.kc,← length_word (rows P (both P.keyCode)) u.K]
    simp only [List.take_add,← List.drop_drop,List.take_left,List.drop_left,List.append_assoc]
  · simp only [takeWrites,honestInner,word_sum_inr,readyValue,List.nil_append,
      List.cons_append,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      ite_true,CertifiedFixedCodec.word_prod,List.append_assoc]
    rw [← length_word (honestWrites P matrix) w,List.take_left]

end QromOT.BatchOT.Global.CertifiedFixedCodec
