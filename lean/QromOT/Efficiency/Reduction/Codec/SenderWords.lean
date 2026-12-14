import QromOT.Efficiency.Reduction.Codec.Defaults
import QromOT.Security.FiatShamir.FSFirstKeys

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows recvCoins receiverPhase)
open HonestQPTFrame CertifiedPartyUniform Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem word_transfer {A B : Type} (c : BitCode A) (e : B ≃ A) (x : B) :
    word (c.transfer e) x = word c (e x) := rfl

theorem word_phase_start {P : Params} (D : Fields P) :
    word (receiverPhase P D) FS.ReceiverPhase.start =
      List.replicate (receiverPhase P D).width false := by
  change List.ofFn ((receiverPhase P D).enc FS.ReceiverPhase.start) = _
  rw [HonestQPTState.initialPhase_zero,List.ofFn_const]

def senderBlankWidth (P : Params) (D : Fields P) : ℕ :=
  (option (choice P)).width + ((receiverPhase P D).width +
    ((option (message P D)).width + (option (message P D)).width))

theorem senderBlankWidth_ppt {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
    (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => senderBlankWidth (F k) (D k)) encUnary encUnary := by
  let m := width_option (message_width w)
  exact ComputableInPolyTime.unary_add' (width_option (choices_width w))
    (ComputableInPolyTime.unary_add' (phase_width w) (ComputableInPolyTime.unary_add' m m))

/-- The encoding starts with the branches and key-generation coins, followed
by the independent nonce and seed regions. -/
theorem word_senderCoins {P : Params} (T : TapeFields P) (D : Fields P) (d : FS.KeyMemory.Coins P) :
    word (senderCoins P T D) d =
      word (rows P zmod2Code) d.b ++ (word (rows P T.keygen) d.kc ++
        (word (SimQPT.nonce P) d.n ++ (word P.seedCode d.ρ ++ word D.outSeed d.ab))) := by
  simp only [senderCoins,word_transfer,Equiv.coe_fn_mk,word_prod]

/-- The initial receiver state copies exactly the branch-selected pads and
the public first-message keys, then appends the all-zero phase and mailboxes. -/
theorem word_senderMemory_initial {P : Params} (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) :
    word (senderMemory P T D) d.initial =
      (word (rows P zmod2Code) d.b ++ (word (rows P T.keygen) d.kc ++
        (word (rows P P.padCode) (fun i => (d.n i).2.2 (d.b i)) ++
          (word (rows P P.padCode) (fun i => (d.n i).2.1 (d.b i)) ++
            (word P.seedCode d.ρ ++ word D.outSeed d.ab))))) ++
      (word (flight1Code P) (firstFlight d.n) ++ List.replicate (senderBlankWidth P D) false) := by
  simp only [senderMemory, FS.KeyMemory.Coins.initial, word_transfer, Equiv.coe_fn_mk, word_prod,
    recvCoins, FS.nonceCoins, word_option_none, word_phase_start,
    senderBlankWidth, List.replicate_add, List.append_assoc]

end QromOT.BatchOT.Global.CertifiedFixedCodec
