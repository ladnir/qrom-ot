import EchoOT.BatchOT.Global.M6SimQPTIdealStage
import EchoOT.BatchOT.Global.M6SimQPTSparseStage

/-! # Lower the actual receiver sparse pipeline component by component -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike
open M6HonestQPTSparse (Entry table)

variable {P : Params} {Sid : Type} [Session Sid]
    (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem lowerRuntime_readTape
    (read : (x : P.Addr) → ReceiverRuntime.Runtime P Sid (P.Val x))
    (xs : List P.Addr) (t : List (Entry P)) :
    lowerRuntime sid w lend pos limit (readTape read xs t) =
      readTape (fun x => lowerRuntime sid w lend pos limit (read x)) xs t := by
  induction xs generalizing t with
  | nil => exact lowerRuntime_pure sid w lend pos limit t
  | cons x xs ih =>
    simp only [readTape,lowerRuntime_bind,ih]

variable [Nonempty P.Table]

abbrev lower (α : Type) := FunctionOracleComp (DeviceOperation ⊕ w.Channel) α

theorem lowered_receiver_correction (mem : ReceiverCore.Memory P) (f5 : P.Flight5) :
    lowerRuntime sid w lend pos limit (sourceCorrection sid mem f5) = (do
      let st ← lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .query))
      if ready st then
        let _ ← lowerRuntime sid w lend pos limit
          (ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.choose (chosen mem.r f5))))
        let _ ← lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .deliver))
        let out ← lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.query)))
        match out with
        | .inl (some (.delivered v)) =>
          let t ← readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
            (readOrder (receiverOutCells mem.r mem.ζ f5)) []
          let f6 : P.Flight6 := (mem.ζ, simF6 mem.r mem.ζ (table dfltTable t) f5 mem.oM v)
          return (some (.payload f6),{mem with phase := .done f5, out := some (.f6 f6), rOut := some (.f5 f5)})
        | _ => pure (none,{mem with rOut := some (.f5 f5)})
      else pure (none,{mem with rOut := some (.f5 f5)})) := by
  unfold sourceCorrection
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

variable [Nonempty P.Seed] [Nonempty P.Offset]

theorem lowered_receiver_keys (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    lowerRuntime sid w lend pos limit (sourceKeys sid encS mem K) = (do
      let d ← lowerRuntime sid w lend pos limit (ReceiverRuntime.readFirst sid K)
      let ρ ← lowerRuntime sid w lend pos limit (ReceiverRuntime.readChallenge sid (d,mem.h))
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let t ← readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
        (readOrder (packetReads K ∪ tagReads ρ)) []
      let u ← readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
        (readOrder (packetReads₂ K (table dfltTable t) ∪ receiverTagCells mem.r mem.η ρ (table dfltTable t))) t
      let f4 : P.Flight4 :=
        ((Receiver.Glue.rowsPart P encS).pkt (table dfltTable u) mem.r mem.η mem.ξ K ρ,
          tagsO mem.r mem.η (table dfltTable u) opposite ρ)
      let ok ← lowerRuntime sid w lend pos limit (ReceiverRuntime.install (Sid := Sid) (f4.1,mem.h))
      let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
      return if ok then (some (.response f4),ReceiverWriteSource.afterF4 pre f4) else (none,mem)) := by
  simp only [sourceKeys,lowerRuntime_bind,lowerRuntime_sample,lowerRuntime_readTape,lowerRuntime_pure]

end EchoOT.BatchOT.Global.M6SimQPT
