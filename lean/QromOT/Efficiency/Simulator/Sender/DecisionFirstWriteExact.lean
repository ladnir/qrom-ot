import QromOT.Efficiency.Simulator.Sender.DecisionFirstWritePPT

set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField
open HonestQPTAddrWord HonestQPTRecord HonestQPTFirst CertifiedRows CertifiedPartyUniform CertifiedSetupWords
open SimQPT (nonce both)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {Sid : Type} [Session Sid]

private theorem bit_word (a : ZMod 2) : [decide (a = 1)] = word zmod2Code a := by
  revert a
  decide

private theorem bit_flip (a : ZMod 2) : (!decide (a = 1)) = decide (a + 1 = 1) := by
  revert a
  decide

theorem firstEntryWord_exact (sid : Sid) (W : WriteFields F D) (k : ℕ)
    (n : FirstNonce (F k)) (ks : (F k).Row → ZMod 2 → (F k).Key) (j : (F k).Row)
    (kind : Bool) (a : ZMod 2) :
    firstEntryWord sid W k ((F k).rowEnum j).val (word (nonce (F k)) n)
      (word (rows (F k) (both (F k).keyCode)) ks) kind (decide (a = 1)) =
      Encoding.delimit (entryEnc (F k) sid (if kind then fCell (firstFlight n) (firstPads n) ks a j
        else hCell (firstFlight n) (firstPads n) a j)) := by
  unfold firstEntryWord
  dsimp only
  rw [firstToken_exact,firstPadWord_exact,bit_word]
  simp only [ite_true]
  cases kind
  · rw [bit_flip]
    simp only [Bool.false_eq_true,ite_false,firstPadWord_exact,rowWord,rowIndex_exact,Equiv.symm_apply_apply]
    rw [W.alg.padAdd.exact,W.h.exact]
    rw [h_exact,place_main_exact]
    exact congrArg Encoding.delimit (entry_shape sid _ _).symm
  · simp only [ite_true,firstKeyWord_exact,rowWord,rowIndex_exact,Equiv.symm_apply_apply]
    rw [W.alg.keySub.exact,W.f.exact]
    rw [f_exact,place_main_exact]
    exact congrArg Encoding.delimit (entry_shape sid _ _).symm

theorem firstInstallWord_exact (sid : Sid) (W : WriteFields F D) (k : ℕ)
    (n : FirstNonce (F k)) (ks : (F k).Row → ZMod 2 → (F k).Key) :
    firstInstallWord sid W k (word (nonce (F k)) n) (word (rows (F k) (both (F k).keyCode)) ks) =
      encList (entryEnc (F k) sid) (AuthSender.write (firstFlight n) (firstPads n) ks) := by
  have step (kind : Bool) (a : ZMod 2) :
      (((List.range (Fintype.card (F k).Row)).map fun i => firstEntryWord sid W k i (word (nonce (F k)) n)
        (word (rows (F k) (both (F k).keyCode)) ks) kind (decide (a = 1)))).flatten =
      encList (entryEnc (F k) sid) ((CertifiedFixed.setupRows (F k)).map fun j =>
        if kind then fCell (firstFlight n) (firstPads n) ks a j else hCell (firstFlight n) (firstPads n) a j) := by
    rw [List.map_range_eq_ofFn,encList_eq_encList_bits_map]
    simp only [CertifiedFixed.setupRows,List.finRange,List.map_ofFn]
    congr 1
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simpa only [Equiv.apply_symm_apply,Function.comp_apply,encBits_apply] using
      firstEntryWord_exact sid W k n ks ((F k).rowEnum.symm i) kind a
  have h0 : decide ((0 : ZMod 2) = 1) = false := rfl
  have h1 : decide ((1 : ZMod 2) = 1) = true := rfl
  rw [firstInstallWord,write_eq,encAppend,encAppend,encAppend]
  dsimp only
  rw [← h0,← h1,step,step,step,step]
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
