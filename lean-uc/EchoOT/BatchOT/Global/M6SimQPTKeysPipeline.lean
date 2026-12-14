import EchoOT.BatchOT.Global.M6SimQPTPayloadStage

/-! # Native keys branch assembled from its individual computational stages -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Sim Receiver.Glue Receiver.HiddenSpike
open M6NetworkPorts M6HonestQPTSparse
open Turing.MultiTapeTM

variable {α Op : Type} [DecidableEq Op] {i : α ↪ List Bool} {P : α → Params}
  (s : (a : α) → ReceiverCore.Memory (P a)) (K : (a : α) → (P a).Flight1)

def keysResult {Q : Params} (s : ReceiverCore.Memory Q) (K : Q.Flight1) (ρ : Q.Seed)
    (r : Q.Flight4) (ok : Bool) : CorrectionResult Q :=
  let pre := {s with phase := .wait3 K, out := some (.f2 s.h), rOut := some (.f3 ρ)}
  if ok then (some (.response r),ReceiverWriteSource.afterF4 pre r) else (none,s)

def keysPipeline
    (first : (a : α) → FunctionOracleComp Op (BitVec (P a).wb))
    (challenge : (a : α) → BitVec (P a).wb → FunctionOracleComp Op (P a).Seed)
    (opposite : (a : α) → FunctionOracleComp Op ((P a).Check → ZMod 2))
    (flight : (a : α) → (P a).Seed → ((P a).Check → ZMod 2) → FunctionOracleComp Op (P a).Flight4)
    (install : (a : α) → (P a).Packet → FunctionOracleComp Op Bool) (a : α) :
    FunctionOracleComp Op (CorrectionResult (P a)) := do
  let d ← first a
  let ρ ← challenge a d
  let o ← opposite a
  let f ← flight a ρ o
  let ok ← install a f.1
  return keysResult (s a) (K a) ρ f ok

section Native

variable {Q : Params} {Sid : Type} [Session Sid] [Nonempty Q.Table] [Nonempty Q.Seed] [Nonempty Q.Offset]
    (sid : Sid) (w : WordInterface (SimImport Q Sid))
    {card : SimQuery Q Sid → ℕ} (lend : ∀ j, SimLending Q Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W Q Sid)) (limit : ℕ)

theorem receiver_keys_pipeline_eq (encS : ProbComp Q.EncCoins) (mem : ReceiverCore.Memory Q) (K : Q.Flight1) :
    lowerRuntime sid w lend pos limit (sourceKeys sid encS mem K) =
      keysPipeline (fun _ : Unit => mem) (fun _ => K)
        (fun _ => lowerRuntime sid w lend pos limit (ReceiverRuntime.readFirst sid K))
        (fun _ d => lowerRuntime sid w lend pos limit (ReceiverRuntime.readChallenge sid (d,mem.h)))
        (fun _ => ProbOracleComp.sample (ProbComp.uniform (Q.Check → ZMod 2)))
        (fun _ ρ opposite => do
          let t ← readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
            (readOrder (packetReads K ∪ tagReads ρ)) []
          let u ← readTape (fun x => lowerRuntime sid w lend pos limit (ReceiverRuntime.readMain sid x))
            (readOrder (packetReads₂ K (table dfltTable t) ∪ receiverTagCells mem.r mem.η ρ (table dfltTable t))) t
          pure ((rowsPart Q encS).pkt (table dfltTable u) mem.r mem.η mem.ξ K ρ,
            tagsO mem.r mem.η (table dfltTable u) opposite ρ))
        (fun _ packet => lowerRuntime sid w lend pos limit (ReceiverRuntime.install (Sid := Sid) (packet,mem.h))) () := by
  rw [lowered_receiver_keys]
  simp only [keysPipeline,keysResult,bind_assoc,pure_bind]

end Native

end EchoOT.BatchOT.Global.M6SimQPT
