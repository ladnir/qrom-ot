import EchoOT.BatchOT.Global.M6SimQPTSparseStamp
import EchoOT.BatchOT.Global.M6SimQPTReadAddress

/-! # Compositional lowering of actual receiver-runtime primitives -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting GlobalLayout BasisGates M6SimLower
open Turing.MultiTapeTM

variable {P : Params} {Sid : Type} [Session Sid] (sid : Sid)
    (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

abbrev lowerRuntime {α : Type} (x : ReceiverRuntime.Runtime P Sid α) :=
  qLowerWith w lend pos limit
    (ProbOracleComp.simulate (replace load) (stampedRuntime sid {1} x))

theorem lowerRuntime_bind {α β : Type} (x : ReceiverRuntime.Runtime P Sid α)
    (next : α → ReceiverRuntime.Runtime P Sid β) :
    lowerRuntime sid w lend pos limit (x >>= next) =
      lowerRuntime sid w lend pos limit x >>= fun a => lowerRuntime sid w lend pos limit (next a) := by
  simp only [lowerRuntime,stampedRuntime,ProbOracleComp.simulate_bind,qLowerWith_bind]

theorem lowerRuntime_pure {α : Type} (x : α) :
    lowerRuntime sid w lend pos limit (pure x) = pure x := by
  simp only [lowerRuntime,stampedRuntime,ProbOracleComp.simulate_pure,qLowerWith_pure]

theorem lowerRuntime_map {α β : Type} (f : α → β) (x : ReceiverRuntime.Runtime P Sid α) :
    lowerRuntime sid w lend pos limit (f <$> x) = f <$> lowerRuntime sid w lend pos limit x := by
  simp only [lowerRuntime,stampedRuntime,ProbOracleComp.simulate_map,qLowerWith_map]

theorem lowerRuntime_sample {α : Type} (x : ProbComp α) :
    lowerRuntime sid w lend pos limit (ProbOracleComp.sample x) = ProbOracleComp.sample x := by
  simp only [lowerRuntime,stampedRuntime,ProbOracleComp.simulate_sample,qLowerWith_sample]

theorem lowerRuntime_read (h : HashPort) (x : Word (h.inputBits P)) :
    let e : ReceiverRuntime.Reg P Sid ↪ ReceiverRuntime.W P Sid := Function.Embedding.inl
    let q := simulatorEval P Sid
    List.ofFn <$> lowerRuntime sid w lend pos limit (ReceiverRuntime.readNative sid h x) =
      answerPrefix (h.outputBits P) <$>
        readPort (w.channel q) (encProd encBits (encList encUnary) (w.request q, lentPositions pos (lend q) e))
          (List.ofFn fun j => pos (e j)) (addressBits P Sid)
          (packedReadAddress sid h (List.ofFn x)
            (BitCode.supWidth portIndex (fun g => BitCode.bits (g.inputBits P)) - h.inputBits P) ++
            List.replicate (answerBits P) false) := by
  dsimp only
  unfold lowerRuntime stampedRuntime
  rw [receiver_stamp_read, simulator_word_read, List.ofFn_fin_append, encode_readAddress]
  simp only [nativeWord_prefix, show (0 : Word (answerBits P)) = fun _ => false from rfl, List.ofFn_const]
  rfl

end EchoOT.BatchOT.Global.M6SimQPT
