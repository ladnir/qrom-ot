import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiver
import EchoOT.BatchOT.Global.M6SimQPTKeysPipeline
import EchoOT.BatchOT.Global.M6SimQPTReceiverDispatch

/-! # Exact word programs of the explicit receiver branches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Sim Receiver.Glue Receiver.HiddenSpike
open M6SimQPT M6HonestQPTSparse SessionRouting

variable {P : Params} {Sid : Type} [Session Sid]
    (defaults : Defaults P) (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem explicit_correction_word_eq (mem : ReceiverCore.Memory P) (f5 : P.Flight5) :
    lowerRuntime sid w lend pos limit (receiverCorrection defaults sid mem f5) =
      correctionPipeline (fun _ : Unit => mem) (fun _ => f5)
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .query)))
        (fun _ => lowerRuntime sid w lend pos limit
          (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.choose (chosen mem.r f5)))))
        (fun _ => lowerRuntime sid w lend pos limit
          (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .deliver)))
        (fun _ => lowerRuntime sid w lend pos limit
          (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.query))))
        (fun _ v => do
          let t ← readTape (fun x => lowerRuntime sid w lend pos limit (readMain defaults sid x))
            (readOrder (receiverOutCells mem.r mem.ζ f5)) []
          pure (correctionPayload mem f5 v (table defaults.table t))) () := by
  unfold receiverCorrection correctionPipeline
  simp only [lowerRuntime_bind]
  apply bind_congr
  intro st
  split
  · simp only [lowerRuntime_bind]
    apply bind_congr
    intro _
    apply bind_congr
    intro _
    apply bind_congr
    intro out
    rcases out with (_ | ⟨v⟩ | _) | _ <;>
      simp [lowerRuntime_pure,lowerRuntime_map,lowerRuntime_readTape]
  · exact lowerRuntime_pure sid w lend pos limit _

variable [Nonempty P.Offset]

theorem explicit_keys_word_eq (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    lowerRuntime sid w lend pos limit (receiverKeys defaults sid encS mem K) =
      keysPipeline (fun _ : Unit => mem) (fun _ => K)
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.readFirst sid K))
        (fun _ d => lowerRuntime sid w lend pos limit (readChallenge defaults sid (d,mem.h)))
        (fun _ => ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2)))
        (fun _ ρ opposite => do
          let t ← readTape (fun x => lowerRuntime sid w lend pos limit (readMain defaults sid x))
            (readOrder (packetReads K ∪ tagReads ρ)) []
          let u ← readTape (fun x => lowerRuntime sid w lend pos limit (readMain defaults sid x))
            (readOrder (packetReads₂ K (table defaults.table t) ∪ receiverTagCells mem.r mem.η ρ (table defaults.table t))) t
          pure ((rowsPart P encS).pkt (table defaults.table u) mem.r mem.η mem.ξ K ρ,
            tagsO mem.r mem.η (table defaults.table u) opposite ρ))
        (fun _ packet => lowerRuntime sid w lend pos limit (ReceiverRuntime.install (Sid := Sid) (packet,mem.h))) () := by
  simp only [receiverKeys, keysPipeline,lowerRuntime_bind,lowerRuntime_sample,
    lowerRuntime_readTape,lowerRuntime_pure,bind_assoc,pure_bind]

theorem explicit_schedule_word_eq (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    lowerRuntime sid w lend pos limit (receiverSchedule defaults sid encS q s) =
      dispatchSource (fun _ : Unit => receiverPlan q s)
        (fun _ K box => (fun r => (r.1,⟨r.2,box⟩)) <$>
          lowerRuntime sid w lend pos limit (receiverKeys defaults sid encS s.core K))
        (fun _ f5 box => (fun r => (r.1,⟨r.2,box⟩)) <$>
          lowerRuntime sid w lend pos limit (receiverCorrection defaults sid s.core f5)) () := by
  unfold receiverSchedule
  cases h : receiverPlan q s <;> simp [runReceiver,dispatchSource,lowerRuntime_pure,lowerRuntime_map]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
