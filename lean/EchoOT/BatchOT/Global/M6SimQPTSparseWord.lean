import EchoOT.BatchOT.Global.M6SimQPTSparse

/-! # Word-loop correctness for typed sparse simulator reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue Receiver.Sim Receiver.HiddenSpike M6HonestQPTSparse
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} {α Ch : Type}

theorem wordLoop_eq_typed (a : α)
    (read : (x : P.Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) (P.Val x))
    (address : P.Addr → List Bool) (entry : Entry P → List Bool)
    (primitive : α → List Bool → List (List Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (hread : ∀ x (t : List (Entry P)), primitive a (address x) (t.map entry) = (fun v => entry ⟨x,v⟩) <$> read x)
    (xs : List P.Addr) (t : List (Entry P)) :
    Prod.snd <$> OracleComp.iterate xs.length (wordStep primitive a) (xs.map address, t.map entry) =
      List.map entry <$> readTape read xs t := by
  induction xs generalizing t with
  | nil => simp [readTape]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, OracleComp.iterate_succ_bind, wordStep, List.tail_cons,
      List.headD_cons, hread, bind_map_left, map_bind, readTape]
    apply bind_congr
    intro v
    simpa only [List.map_cons] using ih (⟨x,v⟩ :: t)

variable {V ι : Type} {I : ι → Type}
  [Nonempty P.Table] [Nonempty P.Offset]

theorem receiverF4_sparse
    (act : (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → ProbOracleComp I (ROPorts P V q))
    (encS : ProbComp P.EncCoins) (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P)
    (f1 : P.Flight1) (ρ : P.Seed) (o : P.Check → ZMod 2) :
    ProbOracleComp.simulate act (readReceiverF4 encS r η ξ f1 ρ o) = (do
      let t ← readTape (fun x => ProbOracleComp.simulate act (readMain x)) (readOrder (packetReads f1 ∪ tagReads ρ)) []
      let u ← readTape (fun x => ProbOracleComp.simulate act (readMain x))
        (readOrder (packetReads₂ f1 (table dfltTable t) ∪ receiverTagCells r η ρ (table dfltTable t))) t
      pure ((rowsPart P encS).pkt (table dfltTable u) r η ξ f1 ρ, tagsO r η (table dfltTable u) o ρ)) :=
  readEval_sparse _ _ _ _ _

omit [Nonempty P.Offset] in
theorem receiverF6_sparse
    (act : (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → ProbOracleComp I (ROPorts P V q))
    (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) (oM : Fin P.n → P.M) (v : P.Output) :
    ProbOracleComp.simulate act (readReceiverF6 r ζ f5 oM v) = (do
      let t ← readTape (fun x => ProbOracleComp.simulate act (readMain x)) (readOrder (receiverOutCells r ζ f5)) []
      pure (ζ, simF6 r ζ (table dfltTable t) f5 oM v)) := by
  rw [readReceiverF6, readEval_sparse]
  apply bind_congr
  intro t
  simp [readOrder, readTape]

end EchoOT.BatchOT.Global.M6SimQPT
