import EchoOT.BatchOT.Global.M6SimQPTExplicitKeysFinish
import EchoOT.BatchOT.Global.M6SimQPTReceiverOpposite
import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverWords

/-! # Exact packed keys activation of the corrupted receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6SimQPT M6PartyUniform
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTFirst M6HonestQPTState M6HonestQPTTags
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))

def receiverKeysProgram (k cap : ℕ) (keys labels salt d0 d1 coins digest core stable box : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) := do
  let h ← firstReplyWord D sid external k keys
  let seed ← challengeReplyWord D sid external d k (h ++ digest)
  let o ← ProbOracleComp.sample (word (oppositeCode D k) <$> ProbComp.uniform ((F k).Check → ZMod 2))
  let f ← responseWord D sid external R A B I k keys labels seed salt d0 d1 coins o
  let ok ← networkWord D sid external (true :: true ::
    bindingWriteWord (F k) sid (f.take (packetCode (F k)).width) digest) cap routedInstall
  pure (receiverKeysFinishWord (D k) core stable box seed f ok)

theorem receiverKeysProgram_exact (k cap : ℕ) [Nonempty (F k).Offset] (encS : ProbComp (F k).EncCoins)
    (hd : R.fallback k = (d k).table) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (s : ReceiverCore.Memory (F k)) (K : (F k).Flight1) (box : Option (FS.Message (F k))) :
    receiverKeysProgram D sid external R A B I d k cap (word (flight1Code (F k)) K)
      (word (rows (F k) (F k).labCode) s.r) (word (F k).saltCode s.η)
      (word (F k).offsetCode s.ξ.1) (word (F k).offsetCode s.ξ.2.1)
      (word (rows (F k) (T k).encryption) s.ξ.2.2) (word (digestCode (F k)) s.h)
      (word (M6SimQPT.receiverCore (F k) (T k) (D k)) s) (receiverStableWord (D k) (T k) s)
      (word (realReply (F k) (D k)) box) =
    (fun (u : CorrectionResult (F k)) => word (receiverResultCode (F k) (D k) (T k)) (u.1,⟨u.2,box⟩)) <$>
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos cap (receiverKeys (d k) sid encS s K) := by
  unfold receiverKeysProgram
  rw [firstReplyWord_exact D sid external k K pos cap hp,bind_map_left,explicit_keys_word_eq]
  unfold keysPipeline
  simp only [map_bind]
  apply bind_congr
  intro h
  simp only [challengeReplyWord_exact D sid external d k h s.h pos cap hp,bind_map_left]
  apply bind_congr
  intro ρ
  rw [ProbOracleComp.sample_map,bind_map_left]
  apply bind_congr
  intro o
  erw [responseWord_exact D sid external R A B I k encS (d k) hd pos hp cap s K ρ o]
  rw [bind_map_left]
  apply bind_congr
  intro f
  change _ = (fun u : CorrectionResult (F k) => word (receiverResultCode (F k) (D k) (T k)) (u.1,⟨u.2,box⟩)) <$>
    (do let ok ← lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (ReceiverRuntime.install (Sid := Sid) (f.1,s.h)); pure (keysResult s K ρ f ok))
  have hpak : (word (flight4 (F k) (D k)) f).take (packetCode (F k)).width = word (packetCode (F k)) f.1 := by
    rw [flight4,word_prod,← length_word (packetCode (F k)) f.1,List.take_left]
  rw [hpak,bindingWriteWord_eq sid f.1 s.h, ← receiver_install_word D sid external k pos cap (f.1,s.h)]
  simp only [map_bind,map_pure]
  apply bind_congr
  intro ok
  rw [receiverKeysFinishWord_exact (D k) (T k) s K ρ f box ok]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
