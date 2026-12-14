import EchoOT.BatchOT.Global.M6PassiveQPTPorts
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPayloadLower

/-! The basis reads of the explicit sender use the same physical request word. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact SessionRouting BasisGates M6SimLower
open M6NetworkPorts M6NetworkCodecs M6SimQPT M6HonestQPTRecord M6HonestQPTReadWord
open M6HonestQPTAddrWord
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem lowerSender_readNative_eq (k : ℕ) (h : HashPort) (x : Word (h.inputBits (F k)))
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ) :
    lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (SenderRuntime.readNative sid h x) =
    lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (ReceiverRuntime.readNative sid h x) := by
  unfold lowerSender lowerRuntime stampedRuntime
  rw [sender_stamp_read,receiver_stamp_read]

theorem sender_fetchMain_exact (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) (x : (F k).Addr) :
    M6PassiveQPT.fetchMain D sid external k (keyWord sid x) = List.ofFn <$>
      lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos cap (SenderRuntime.readNative sid .main (code (F k).Addr x)) := by
  rw [lowerSender_readNative_eq,receiver_read_word_exact D sid external k _ _ pos cap hp]
  rfl

theorem sender_fetchMain_ppt (R : ReadFields F sid) :
    IsOraclePPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool =>
      M6PassiveQPT.fetchMain D sid external p.1 p.2) :=
  receiver_read_word_ppt D sid external (R.addressWidth.comp (fst encUnary encBits))
    (R.answerWidth.comp (fst encUnary encBits)) (R.nativeWidth.comp (fst encUnary encBits)) (snd encUnary encBits)

theorem sender_bind_exact (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) (x : (F k).Packet) :
    M6PassiveQPT.digestRead D sid external k .bind (word (packetCode (F k)) x) =
      word (digestCode (F k)) <$>
        lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (SenderRuntime.readBind sid x) := by
  unfold SenderRuntime.readBind
  rw [lowerSender,ProbOracleComp.simulate_map,ProbOracleComp.simulate_map,ProbOracleComp.simulate_map,qLowerWith_map,Functor.map_map]
  have he := place_exact (P := F k) sid .bind (code (F k).Packet x)
  change place sid .bind _ (word (packetCode (F k)) x) = _ at he
  simp only [M6PassiveQPT.digestRead,he]
  have hr := (receiver_read_word_exact D sid external k .bind (code (F k).Packet x) pos cap hp).symm
  rw [← lowerSender_readNative_eq] at hr
  refine hr.trans ?_
  apply congrArg (fun f => f <$> _)
  funext y
  change List.ofFn y = List.ofFn ((bitVecEquiv (F k).wb) ((bitVecEquiv (F k).wb).symm y))
  rw [Equiv.apply_symm_apply]

theorem sender_seed_exact (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (d : Defaults (F k)) (f g : BitVec (F k).wb) :
    M6PassiveQPT.seedRead D sid external k d.seed (word (digestCode (F k)) f) (word (digestCode (F k)) g) =
      word (F k).seedCode <$>
        lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (senderSeed d sid (f,g)) := by
  have he := place_exact (P := F k) sid .challenge (code (FS.Digests (F k)) (f,g))
  change place sid .challenge _ (word (digestsCode (F k).wb) (f,g)) = _ at he
  unfold digestsCode at he
  rw [M6PartyUniform.word_prod] at he
  have hr := (receiver_read_word_exact D sid external k .challenge (code (FS.Digests (F k)) (f,g)) pos cap hp).symm
  change receiverReadWord D sid external _ _ (F k).seedCode.width _ = _ at hr
  rw [← lowerSender_readNative_eq] at hr
  simp only [M6PassiveQPT.seedRead,he,hr,senderSeed,lowerSender_bind,lowerSender_pure,
    map_eq_pure_bind,bind_assoc,pure_bind]
  apply bind_congr
  intro b
  rw [readWord_ofFn]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
