import EchoOT.BatchOT.Global.M6HonestQPTSparse
import EchoOT.BatchOT.Global.ReceiverRuntime

/-! # Sparse typed read transcripts for the corrupt-receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue
open M6HonestQPTSparse (Entry table)

variable {P : Params} {ι : Type} {I : ι → Type}

/-- Accumulate only the addresses actually read. The typed decoder for a
reply belongs to the primitive read, independent of the transcript. -/
def readTape (read : (x : P.Addr) → ProbOracleComp I (P.Val x)) :
    List P.Addr → List (Entry P) → ProbOracleComp I (List (Entry P))
  | [], t => pure t
  | x :: xs, t => do
    let v ← read x
    readTape read xs (⟨x,v⟩ :: t)

theorem readList_sparse {V : Type}
    (act : (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → ProbOracleComp I (ROPorts P V q))
    (default : P.Table) (xs : List P.Addr) (t : List (Entry P)) :
    ProbOracleComp.simulate act (readList xs (table default t)) =
      table default <$> readTape (fun x => ProbOracleComp.simulate act (readMain x)) xs t := by
  induction xs generalizing t with
  | nil => simp [readList, readTape]
  | cons x xs ih =>
    simp only [readList, readTape, ProbOracleComp.simulate_bind, map_bind]
    apply bind_congr
    intro v
    exact ih (⟨x,v⟩ :: t)

theorem readEval_sparse {V β : Type}
    (act : (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → ProbOracleComp I (ROPorts P V q))
    (default : P.Table) (A : Finset P.Addr) (B : P.Table → Finset P.Addr) (f : P.Table → β) :
    ProbOracleComp.simulate act (readEval default A B f) = (do
      let t ← readTape (fun x => ProbOracleComp.simulate act (readMain x)) (readOrder A) []
      let u ← readTape (fun x => ProbOracleComp.simulate act (readMain x)) (readOrder (B (table default t))) t
      pure (f (table default u))) := by
  unfold readEval readSet
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  change (ProbOracleComp.simulate act (readList (readOrder A) (table default [])) >>= _) = _
  rw [readList_sparse, bind_map_left]
  apply bind_congr
  intro t
  rw [readList_sparse, bind_map_left]

end EchoOT.BatchOT.Global.M6SimQPT
