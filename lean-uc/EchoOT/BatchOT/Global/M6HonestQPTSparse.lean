import EchoOT.BatchOT.Global.M6HonestQPTRead
import EchoOT.BatchOT.Global.ReceiverHonestProgram
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.RealizePPT

/-! # Sparse read loop for the real receiver and sender -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace EchoOT.BatchOT.Global.M6HonestQPTSparse

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

abbrev Entry (P : Params) := Σ x : P.Addr, P.Val x

/-- Interpret the sparse transcript in reverse chronological order, exactly
as updates to the original fallback table. -/
def table (dflt : P.Table) : List (Entry P) → P.Table
  | [] => dflt
  | ⟨x,v⟩ :: t => Function.update (table dflt t) x v

def cellsSparse (dflt : P.Table) : List P.Addr → List (Entry P) → Code P (List (Entry P))
  | [], t => pure t
  | x :: xs, t => do
    let y ← get .main (code P.Addr x)
    let v := (Function.partialInv (mainEnc P x) y).getD (table dflt t x)
    cellsSparse dflt xs (⟨x,v⟩ :: t)

/-- This sparse evaluator preserves order, multiplicity and fallback on
every syntactic reply, including malformed basis measurements. -/
theorem cells_eq_sparse (dflt : P.Table) (xs : List P.Addr) (t : List (Entry P)) :
    cells xs (table dflt t) = table dflt <$> cellsSparse dflt xs t := by
  induction xs generalizing t with
  | nil => simp [cells, cellsSparse]
  | cons x xs ih =>
    simp only [cells, cellsSparse, map_bind, table, ← ih]


/-- Both phases retain the same sparse fallback history. The second address
list is computed only after the first batch has answered. -/
theorem staged_eq {β : Type} (dflt : P.Table) (A : Finset P.Addr) (B : P.Table → Finset P.Addr)
    (f : P.Table → β) :
    readValue dflt A B f = (do
      let t ← cellsSparse dflt (readOrder A) []
      let u ← cellsSparse dflt (readOrder (B (table dflt t))) t
      pure (f (table dflt u))) := by
  unfold readValue
  change (do
    let t ← cells (readOrder A) (table dflt [])
    let u ← cells (readOrder (B t)) t
    pure (f u)) = _
  rw [cells_eq_sparse, bind_map_left]
  apply bind_congr
  intro t
  rw [cells_eq_sparse, bind_map_left]


section WordLoop

variable {Ch α : Type} [DecidableEq Ch] {input : α ↪ List Bool}

abbrev Buffer := List (List Bool) × List (List Bool)
abbrev bufferEnc : Buffer ↪ List Bool := encProd (encList encBits) (encList encBits)

/-- Operate on remaining address words and a reverse-chronological sparse
memory. The primitive returns a full canonical address/value entry. -/
def wordStep (read : α → List Bool → List (List Bool) →
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool)) (a : α) (s : Buffer) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) Buffer :=
  (fun v => (s.1.tail, v :: s.2)) <$> read a (s.1.headD []) s.2

/-- Loop over a polynomial number of actual addresses. Every supported
primitive return adds one framed entry and preserves the rest of the bank. -/
theorem wordLoop_ppt
    (read : α → List Bool → List (List Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    {addrs initial : α → List (List Bool)}
    (ha : ComputableInPolyTime addrs input (encList encBits))
    (hi : ComputableInPolyTime initial input (encList encBits))
    (hr : IsOraclePPTOn (encProd input (encProd encBits (encList encBits))) encBits
      (fun x : α × List Bool × List (List Bool) => read x.1 x.2.1 x.2.2))
    (maxEntry : α → ℕ) (hp : PolyBounded (fun a => (input a).length) maxEntry)
    (hb : ∀ a x t v, v ∈ OracleComp.support (read a x t) → v.length ≤ maxEntry a) :
    IsOraclePPTOn input (encList encBits) (fun a =>
      Prod.snd <$> OracleComp.iterate (addrs a).length (wordStep read a) (addrs a, initial a)) := by
  have hstep : IsOraclePPTOn (encProd input bufferEnc) bufferEnc
      (fun x : α × Buffer => wordStep read x.1 x.2) := by
    have harg : ComputableInPolyTime (fun x : α × Buffer => (x.1, x.2.1.headD [], x.2.2))
        (encProd input bufferEnc) (encProd input (encProd encBits (encList encBits))) := by
      unfold Buffer bufferEnc
      realize_ppt
    have hout : ComputableInPolyTime
        (fun x : (α × Buffer) × List Bool => (x.1.2.1.tail, x.2 :: x.1.2.2))
        (encProd (encProd input bufferEnc) encBits) bufferEnc := by
      unfold Buffer bufferEnc
      realize_ppt
    exact (hr.preprocess harg).map_with hout
  have hcount : ComputableInPolyTime (fun a => (addrs a).length) input encUnary :=
    (ComputableInPolyTime.length_list encBits).comp ha
  have hstart : ComputableInPolyTime (fun a => (addrs a, initial a)) input bufferEnc := ha.prod hi
  have hpoly : PolyBounded (fun a => (input a).length) (fun a => 2 * maxEntry a + 1) :=
    ((PolyBounded.const 2).mul hp).add (PolyBounded.const 1)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth hcount hstart hstep hpoly
    (fun a s next hn => by
      unfold wordStep at hn
      obtain ⟨v,hv,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hn
      have ht : (encList encBits s.1.tail).length ≤ (encList encBits s.1).length :=
        ((List.tail_sublist s.1).flatMap (Cslib.Encoding.delimit ∘ encBits)).length_le
      have h : (encBits v).length ≤ maxEntry a := hb a (s.1.headD []) s.2 v hv
      simp only [bufferEnc, encProd_apply, List.length_append, length_delimit, encList_cons]
      omega)
  exact hloop.map (ComputableInPolyTime.snd _ _)


variable (address : P.Addr → List Bool) (entry : Entry P → List Bool)

omit [DecidableEq Ch] in
theorem wordLoop_eq (dflt : P.Table) (a : α)
    (interpret : (q : ReceiverPhysicalTrigger.Action P) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (ReceiverPhysicalTrigger.ActionSpec P q))
    (read : α → List Bool → List (List Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (hread : ∀ x t, read a (address x) (t.map entry) =
      (fun y => entry ⟨x, (Function.partialInv (mainEnc P x) y).getD (table dflt t x)⟩) <$>
        interpret (.inl ⟨HashPort.main, code P.Addr x⟩)) (xs : List P.Addr) (t : List (Entry P)) :
    Prod.snd <$> OracleComp.iterate xs.length (wordStep read a) (xs.map address, t.map entry) =
      List.map entry <$> ProbOracleComp.simulate interpret (cellsSparse dflt xs t) := by
  induction xs generalizing t with
  | nil => simp [cellsSparse]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, OracleComp.iterate_succ_bind, wordStep, List.tail_cons,
      List.headD_cons, hread, Functor.map_map, bind_map_left, map_bind, cellsSparse, ReceiverHonestProgram.get,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    apply bind_congr
    intro y
    simpa only [List.map_cons] using ih (⟨x, (Function.partialInv (mainEnc P x) y).getD (table dflt t x)⟩ :: t)


end WordLoop

end EchoOT.BatchOT.Global.M6HonestQPTSparse
