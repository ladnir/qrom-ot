import QromOT.Efficiency.Simulator.Sender.DecisionFirstKeys

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact BasisGates CertifiedSimLower SimQPT CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTField HonestQPTState HonestQPTReadWord HonestQPTRecord HonestQPTSparse
open HonestQPTFirst HonestQPTAddrWord HonestQPTOrder
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)} {Sid : Type} [Session Sid]

theorem senderKeyRow_exact (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (k : ℕ) (i : (F k).Row) (keys : (F k).Row × ZMod 2 → (F k).KeyCoins)
    (t : List (Entry (F k))) :
    senderKeyRow sid R B k ((F k).rowEnum i).val (word (keyTape (F k) (T k)) keys) (t.map (entry sid)) =
      word (both (F k).keyCode) (Sender.SimS.honestKeys (table (R.fallback k) t) keys i) := by
  have h0 : [false] = word zmod2Code 0 := rfl
  have h1 : [true] = word zmod2Code 1 := rfl
  simp only [senderKeyRow,h0,h1,setupAddr_exact,readLocal_exact]
  rw [decisionKey_exact k i 0 keys,decisionKey_exact k i 1 keys]
  have hh (a : ZMod 2) : B.pubKey.run (k,mainWord (F k) .setupRow (table (R.fallback k) t ⟨.setupRow,i⟩),
      word (T k).keygen (keys (i,a))) = word (F k).keyCode (Sender.SimS.honestKeys (table (R.fallback k) t) keys i a) :=
    B.pubKey_exact k _ _
  rw [hh 0,hh 1]
  unfold both
  rw [CertifiedFixedCodec.word_transfer,packed_vector]
  simp [List.finRange]

def senderKeyWords (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (k : ℕ) (keys : Word) (hist : List Word) : Word :=
  ((List.range (Fintype.card (F k).Row)).map (fun j => senderKeyRow sid R B k j keys hist)).flatten

theorem senderKeyWords_exact (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (k : ℕ) (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) (t : List (Entry (F k))) :
    senderKeyWords sid R B k (word (keyTape (F k) (T k)) keys) (t.map (entry sid)) =
      word (rows (F k) (both (F k).keyCode)) (Sender.SimS.honestKeys (table (R.fallback k) t) keys) := by
  rw [senderKeyWords,List.map_range_eq_ofFn]
  conv_rhs => rw [rows,CertifiedFixedCodec.word_transfer,packed_vector]
  simp only [List.finRange,List.map_ofFn]
  congr 2
  funext j
  simpa only [Equiv.apply_symm_apply,Function.comp_apply,Equiv.arrowCongr_apply,Equiv.refl_apply] using
    senderKeyRow_exact sid R B k ((F k).rowEnum.symm j) keys t

theorem senderKeyWords_lift (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {i : X ↪ Word} {k : X → ℕ} {keys : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k i encUnary)
    (hc : ComputableInPolyTime keys i encBits) (hh : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => senderKeyWords sid R B (k x) (keys x) (hist x)) i encBits := by
  let p := fst i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (senderKeyRow_lift sid R B w wa (hk.comp p) (snd i encUnary) (hc.comp p) (hh.comp p)))

end QromOT.BatchOT.Global.SimQPTExplicit
