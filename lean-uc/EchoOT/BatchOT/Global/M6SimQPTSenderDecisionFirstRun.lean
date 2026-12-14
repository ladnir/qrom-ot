import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionFirstWord
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionFirstWriteExact

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact BasisGates M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6SimQPT
open M6HonestQPTField (Crypto)
open M6HonestQPTReadWord M6HonestQPTAddrWord
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

set_option backward.isDefEq.respectTransparency false in
theorem sender_first_digest_exact (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) (x : (F k).Flight1) :
    M6PassiveQPT.digestRead D sid external k .first (word (flight1Code (F k)) x) =
      word (digestCode (F k)) <$>
        lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (SenderRuntime.readFirst sid x) := by
  erw [sender_read_first_word,receiver_read_word_exact D sid external k _ _ pos cap hp]
  have h := place_exact (P := F k) sid .first (code (F k).Flight1 x)
  change place sid .first _ (word (flight1Code (F k)) x) = _ at h
  rw [M6PassiveQPT.digestRead,h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem senderFirstWord_exact (R : ReadFields F sid) (B : Crypto F D T) (W : M6Rows.WriteFields F D)
    (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (d : Defaults (F k)) (hd : d.table = R.fallback k) (s : SenderRuntime.Memory (F k)) :
    senderFirstWord D sid external R B W k cap (word (nonce (F k)) s.n) (word (keyTape (F k) (T k)) s.k)
      (word (realReply (F k) (D k)) s.fromSender) (word (senderMemory (F k) (T k) (D k)) s) =
    word ((realReply (F k) (D k)).prod (senderMemory (F k) (T k) (D k))) <$>
      lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap (senderFirst d sid s) := by
  rw [senderFirstWord]
  erw [explicit_sender_first_word]
  rw [senderKeyAddresses_exact,← List.map_nil (f := M6HonestQPTRecord.entry sid)]
  rw [senderReadBatch_exact sid R _ k _ [] _ (sender_fetchMain_exact D sid external k pos cap hp),bind_map_left]
  simp only [lowerSender_main,hd,map_bind]
  apply bind_congr
  intro t
  rw [senderKeyWords_exact,firstInstallWord_exact,← sender_install_word]
  apply bind_congr
  intro ok
  cases ok
  · simp only [Bool.false_eq_true,ite_false,map_pure,M6PartyUniform.word_prod,realReply,M6FixedCodec.word_option_none]
  · simp only [ite_true,M6PassiveQPT.firstKeys_exact,sender_first_digest_exact D sid external k pos cap hp,
      map_eq_pure_bind,bind_assoc,pure_bind]
    apply bind_congr
    intro digest
    rw [sender_first_result_layout]
    rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
