module

public import QromOT.Security.Sender.Bridge.Table
public import QromOT.Security.Receiver.Rows.Cut

/-!
# E1 at the sender's packet-hash interface (steps 4 and 9)

Stream 1's E1 (`abs_extractRO_sub_tableHiddenRO_le`) below a closed outer machine `M` that
calls the packet hash, in the event form of `SenderCase`: for every event `S` of the output, the
blind composites with the extractable oracle and with the table oracle give `S` probabilities
within `ε₁ = extractErr₁ P.wb q`, where `q` bounds the packet-hash queries and reads of
`(M.host WZ).link Z`.

The route: `QMachine.run_comp` passes to the program `(M.host WZ).link Z` against the adapted
oracle; `run_hashOfBlind` translates it into a blind program against `forget` of the oracle;
`isCostBounded_liftHash_cost` carries the budget; the event becomes a `Bool` output through
`eventBool S` (classical, so `α` need not be finite); then the cslib E1 applies. With the exact
bridge D7 (`run_comp_hashTable_eq`) the table oracle is replaced by `hashTable P`, the form S2
uses.

## Main definitions

* `eventBool`: the indicator of an event, as a `Bool` output.

## Main results

* `toReal_toOuterMeasure_eq`, `run_map_eq`: events as `Bool` outputs.
* `abs_run_comp_extractable_table_le`: E1 against the adapted table oracle.
* `abs_run_comp_extractable_hashTable_le`, `abs_run_comp_hashTable_extractable_le`: E1 against
  `hashTable P` (steps 4 and 9).
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction Cslib.Crypto

attribute [local instance] packetOrder

/-! ### Events as `Bool` outputs -/

section Event

variable {α β : Type}

open Classical in
/-- **The indicator of an event** as a `Bool` output (classical). -/
noncomputable def eventBool (S : Set α) : α → Bool :=
  fun a => decide (a ∈ S)

/-- **The probability of an event is the success probability of its indicator.** -/
theorem toReal_toOuterMeasure_eq (μ : PMF α) (S : Set α) :
    (μ.toOuterMeasure S).toReal = (Game.succProbability (μ.map (eventBool S)) : ℝ) := by
  rw [Game.coe_succProbability, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext a
  simp [eventBool]

variable {O ιE : Type} {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Postprocessing the output of a run**: running `g <$> Z` is mapping the run of `Z` by `g`. -/
theorem run_map_eq
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (g : α → β)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run (g <$> Z) ρ = (M.run Z ρ).map g := by
  rw [QMachine.run_eq_map_runState, QMachine.run_eq_map_runState, Receiver.Rows.runState_map,
    PMF.map_comp, PMF.map_comp]
  rfl

end Event

/-! ### E1 -/

variable {P : Params} {OA ιE : Type} [Wires OA] {LE : ιE → Type} {E : ιE → Type} {WZ α : Type}
  [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **E1 at the packet-hash interface**: below a closed outer machine `M` whose link with the
program makes at most `q` packet-hash queries and reads, the blind composites with the extractable
oracle and with the table oracle give every event probabilities within `ε₁ = extractErr₁ P.wb q`. -/
theorem abs_run_comp_extractable_table_le (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) {q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost hashCost) ((M.host WZ).link Z) q) :
    |(((M.comp (hashOfBlind (forget (extractableHash P)))).run Z ρ).toOuterMeasure S).toReal -
      (((M.comp (hashOfBlind (forget (tableHash P)))).run Z ρ).toOuterMeasure S).toReal| ≤
      extractErr₁ P.wb q := by
  rw [QMachine.run_comp, QMachine.run_comp, run_hashOfBlind, run_hashOfBlind,
    toReal_toOuterMeasure_eq, toReal_toOuterMeasure_eq, ← run_map_eq,
    ← run_map_eq, Game.coe_succProbability, Game.coe_succProbability, extractableHash, tableHash,
    run_forget_extractable, run_forget_table, coe_extractErr₁]
  refine (abs_extractRO_sub_tableHiddenRO_le (decode P.Packet) _
    ((OracleComp.isCostBounded_map_iff _ _ _).2 (isCostBounded_liftHash_cost _ hq)) _).trans_eq ?_
  ring

/-- **E1 against `hashTable`** (step 4): below a closed outer machine `M` whose link with the
program makes at most `q` packet-hash queries and reads, the blind composite with the extractable
oracle and the composite with `hashTable P` give every event probabilities within `ε₁`. -/
theorem abs_run_comp_extractable_hashTable_le (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) {q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost hashCost) ((M.host WZ).link Z) q) :
    |(((M.comp (hashOfBlind (forget (extractableHash P)))).run Z ρ).toOuterMeasure S).toReal -
      (((M.comp (hashTable P)).run Z ρ).toOuterMeasure S).toReal| ≤ extractErr₁ P.wb q := by
  rw [run_comp_hashTable_eq]
  exact abs_run_comp_extractable_table_le M Z ρ S hq

/-- **E1 against `hashTable`, the other way round** (step 9). -/
theorem abs_run_comp_hashTable_extractable_le (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) {q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost hashCost) ((M.host WZ).link Z) q) :
    |(((M.comp (hashTable P)).run Z ρ).toOuterMeasure S).toReal -
      (((M.comp (hashOfBlind (forget (extractableHash P)))).run Z ρ).toOuterMeasure S).toReal| ≤
      extractErr₁ P.wb q := by
  rw [abs_sub_comm]
  exact abs_run_comp_extractable_hashTable_le M Z ρ S hq

end QromOT.BatchOTq.Sender.Bridge
