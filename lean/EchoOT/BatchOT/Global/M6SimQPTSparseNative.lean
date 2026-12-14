import EchoOT.BatchOT.Global.M6SimQPTSparseWord

/-! # Sparse transcript in the receiver simulator's native schedule -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.Sim Receiver.HiddenSpike
open M6HonestQPTSparse (table)
open ReceiverRuntime (Runtime)

variable {P : Params} {Sid : Type} [Session Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

private abbrev physical (sid : Sid)
    (q : QOp Empty ⊕ (Σ g, RO.lend P g ↪ Empty)) : Runtime P Sid (ROPorts P Empty q) :=
  ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid) (ReceiverCore.oracle q)

omit [Nonempty P.Seed] [Nonempty P.Offset] in
private theorem physical_main (sid : Sid) (x : P.Addr) :
    ProbOracleComp.simulate (physical sid) (readMain x) = ReceiverRuntime.readMain sid x := by
  rw [readMain, ProbOracleComp.simulate_query, physical, ReceiverCore.oracle, ProbOracleComp.simulate_query]
  rfl

/-- Expose the exact sparse implementation inside the actual keys/confirmation
activation, including the independent opposite tags and trusted install. -/
theorem process_keys_sparse (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    ReceiverRuntime.process sid encS mem (.keys K) = (do
      let d ← ReceiverRuntime.readFirst sid K
      let ρ ← ReceiverRuntime.readChallenge sid (d,mem.h)
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let t ← readTape (ReceiverRuntime.readMain sid) (readOrder (packetReads K ∪ tagReads ρ)) []
      let u ← readTape (ReceiverRuntime.readMain sid)
        (readOrder (packetReads₂ K (table dfltTable t) ∪
          receiverTagCells mem.r mem.η ρ (table dfltTable t))) t
      let f4 : P.Flight4 :=
        ((rowsPart P encS).pkt (table dfltTable u) mem.r mem.η mem.ξ K ρ,
          tagsO mem.r mem.η (table dfltTable u) opposite ρ)
      let ok ← ReceiverRuntime.install (Sid := Sid) (f4.1,mem.h)
      let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
      return if ok then (some (.response f4),ReceiverWriteSource.afterF4 pre f4) else (none,mem)) := by
  rw [ReceiverRuntime.process_keys sid encS mem K phase]
  apply bind_congr
  intro d
  apply bind_congr
  intro ρ
  apply bind_congr
  intro o
  rw [ProbOracleComp.simulate_simulate]
  change (ProbOracleComp.simulate (physical sid) (readReceiverF4 encS mem.r mem.η mem.ξ K ρ o) >>= _) = _
  rw [receiverF4_sparse]
  simp only [physical_main, bind_assoc, pure_bind]

/-- Correction waits for a ready ideal status and an actual delivered
payload. Only that branch evaluates the sparse output-pad address set. -/
theorem process_correction_sparse (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (f5 : P.Flight5) (phase : mem.phase = .wait5) :
    ReceiverRuntime.process sid encS mem (.correction f5) = (do
      let st ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .query)
      if ready st then
        let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.choose (chosen mem.r f5)))
        let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .deliver)
        let out ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.query))
        match out with
        | .inl (some (.delivered v)) =>
          let t ← readTape (ReceiverRuntime.readMain sid) (readOrder (receiverOutCells mem.r mem.ζ f5)) []
          let f6 : P.Flight6 := (mem.ζ, simF6 mem.r mem.ζ (table dfltTable t) f5 mem.oM v)
          return (some (.payload f6), {mem with phase := .done f5, out := some (.f6 f6), rOut := some (.f5 f5)})
        | _ => pure (none,{mem with rOut := some (.f5 f5)})
      else pure (none,{mem with rOut := some (.f5 f5)})) := by
  change (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
    (ReceiverCore.send encS {mem with rOut := some (.f5 f5)} (.f5 f5)) >>= fun (r,m') =>
      pure (r.bind FS.ReceiverExchange.decode,m')) = _
  unfold ReceiverCore.send
  simp only [phase, ProbOracleComp.simulate_bind, bind_assoc]
  simp only [ReceiverCore.ideal, ProbOracleComp.simulate_query, ReceiverRuntime.coreInterpret]
  apply bind_congr
  intro st
  by_cases h : ready st
  · simp only [h, ite_true, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ReceiverRuntime.coreInterpret, bind_assoc]
    apply bind_congr
    intro _
    apply bind_congr
    intro _
    apply bind_congr
    intro out
    rcases out with (_ | ⟨v⟩ | _) | _ <;>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, bind_assoc, pure_bind] <;> try rfl
    · rw [ProbOracleComp.simulate_simulate]
      change (ProbOracleComp.simulate (physical sid) (readReceiverF6 mem.r mem.ζ f5 mem.oM v) >>= _) = _
      rw [receiverF6_sparse]
      simp [physical_main, FS.ReceiverExchange.decode]
  · simp [h, ProbOracleComp.simulate_pure]

end EchoOT.BatchOT.Global.M6SimQPT
