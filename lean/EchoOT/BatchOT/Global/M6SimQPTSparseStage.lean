import EchoOT.BatchOT.Global.M6SimQPTReadEntry
import EchoOT.BatchOT.Global.M6SimQPTSparseWord

/-! # One strict sparse read stage, with exact typed transcript semantics -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability
open EchoOT.BatchOTq Compact M6HonestQPTOrder M6HonestQPTSparse
open Turing.MultiTapeTM ComputableInPolyTime

variable {α Ch : Type} [DecidableEq Ch] {i : α ↪ List Bool} {P : α → Params}

def sparseStage (address : α → List (List Bool)) (initial : α → List (List Bool))
    (primitive : α → List Bool → List (List Bool) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool)) (a : α) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List (List Bool)) :=
  Prod.snd <$> OracleComp.iterate (address a).length (wordStep primitive a) (address a,initial a)

omit [DecidableEq Ch] in
/-- Exact sparse interpretation with no assumption on oracle replies. The
primitive law is on canonical typed addresses and the entry code checks its
total decoding before adding the entry. -/
theorem sparseStage_exact
    (xs : (a : α) → List (P a).Addr) (t : (a : α) → List (Entry (P a)))
    (read : (a : α) → (x : (P a).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) ((P a).Val x))
    (primitive : α → List Bool → List (List Bool) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (hread : ∀ a x (trace : List (Entry (P a))),
      primitive a (addrWord x) (trace.map entryWord) = (fun v => entryWord ⟨x,v⟩) <$> read a x)
    (a : α) :
    sparseStage (fun a => (xs a).map addrWord) (fun a => (t a).map entryWord) primitive a =
      List.map entryWord <$> readTape (read a) (xs a) (t a) := by
  unfold sparseStage
  rw [List.length_map]
  exact wordLoop_eq_typed a (read a) addrWord entryWord primitive (hread a) (xs a) (t a)

/-- The constructor accepts only the actual polynomial address and initial
entry words, a strict atomic read proof and the width of one packed entry. -/
theorem sparseStage_ppt
    (address initial : α → List (List Bool))
    (primitive : α → List Bool → List (List Bool) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (ha : ComputableInPolyTime address i (encList encBits))
    (hi : ComputableInPolyTime initial i (encList encBits))
    (hp : IsOraclePPTOn (encProd i (encProd encBits (encList encBits))) encBits
      (fun x : α × List Bool × List (List Bool) => primitive x.1 x.2.1 x.2.2))
    (hw : ComputableInPolyTime (fun a => bits (P a).Addr + (P a).w) i encUnary)
    (length : ∀ a x t v, v ∈ OracleComp.support (primitive a x t) →
      v.length = bits (P a).Addr + (P a).w) :
    IsOraclePPTOn i (encList encBits) (sparseStage address initial primitive) :=
  wordLoop_ppt primitive ha hi hp _ hw.polyBounded (fun a x t v h => (length a x t v h).le)

end EchoOT.BatchOT.Global.M6SimQPT
