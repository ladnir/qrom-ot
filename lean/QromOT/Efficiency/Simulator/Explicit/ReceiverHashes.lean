import QromOT.Efficiency.Simulator.Explicit.ResponseWord
import QromOT.Efficiency.Simulator.Explicit.SeedWord

/-! # First-flight digest and challenge reads of the deployed receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform HonestQPTAddrWord
open HonestQPTReadWord (ReadFields)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
set_option maxHeartbeats 900000

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def firstReplyWord (k : ℕ) (keys : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid) (GlobalLayout.answerBits (F k)) (F k).wb
    (place sid .first (GlobalLayout.addressBits (F k) Sid) keys)

theorem firstReplyWord_exact (k : ℕ) (K : (F k).Flight1) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (limit : ℕ) (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) :
    firstReplyWord D sid external k (word (flight1Code (F k)) K) =
      word (digestCode (F k)) <$> lowerRuntime sid ((imported D sid external).atParam k)
        (importedLend D sid external k) pos limit (ReceiverRuntime.readFirst sid K) := by
  rw [receiver_read_first_word,receiver_read_word_exact D sid external k .first _ pos limit hp]
  unfold firstReplyWord
  erw [place_exact (P := F k) sid .first (code (F k).Flight1 K)]
  rfl

def challengeReplyWord (d : ∀ k, Defaults (F k)) (k : ℕ) (digests : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  (fun w => word (F k).seedCode (readWord (F k).seedCode (d k).seed w)) <$>
    receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid) (GlobalLayout.answerBits (F k))
      (F k).seedCode.width (place sid .challenge (GlobalLayout.addressBits (F k) Sid) digests)

theorem challengeReplyWord_exact (d : ∀ k, Defaults (F k)) (k : ℕ) (h₀ h₁ : BitVec (F k).wb)
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) :
    challengeReplyWord D sid external d k (word (digestCode (F k)) h₀ ++ word (digestCode (F k)) h₁) =
      word (F k).seedCode <$> lowerRuntime sid ((imported D sid external).atParam k)
        (importedLend D sid external k) pos limit (readChallenge (d k) sid (h₀,h₁)) := by
  rw [explicit_seed_word,receiver_read_word_exact D sid external k .challenge _ pos limit hp]
  unfold challengeReplyWord
  have he : List.ofFn (code (FS.Digests (F k)) (h₀,h₁)) =
      word (digestCode (F k)) h₀ ++ word (digestCode (F k)) h₁ := by
    change List.ofFn (Fin.append ((bitVecEquiv (F k).wb) h₀) ((bitVecEquiv (F k).wb) h₁)) = _
    rw [List.ofFn_fin_append]
    rfl
  rw [← he]
  erw [place_exact (P := F k) sid .challenge (code (FS.Digests (F k)) (h₀,h₁))]
  rfl
variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ} (R : ReadFields F sid)

include R in
theorem firstReplyWord_ppt {keys : X → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hx : ComputableInPolyTime keys i encBits)
    (hw : HasWidth (fun j => digestCode (F j))) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => firstReplyWord D sid external (k x) (keys x)) :=
  receiver_read_word_ppt D sid external (R.addressWidth.comp hk) (R.answerWidth.comp hk)
    (hw.comp hk) (place_lift sid .first (R.addressWidth.comp hk) hx)

include R in
theorem challengeReplyWord_ppt (d : ∀ k, Defaults (F k)) {digests : X → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hx : ComputableInPolyTime digests i encBits)
    (hw : HasWidth (fun j => (F j).seedCode)) (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => challengeReplyWord D sid external d (k x) (digests x)) := by
  exact seed_after_read_ppt d hk hv hd (receiver_read_word_ppt D sid external
    (R.addressWidth.comp hk) (R.answerWidth.comp hk) (hw.comp hk)
    (place_lift sid .challenge (R.addressWidth.comp hk) hx))

end QromOT.BatchOT.Global.SimQPTExplicit
