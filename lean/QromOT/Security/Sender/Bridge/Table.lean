module

public import QromOT.Security.Sender.Bridge.Adapter

/-!
# The exact bridge D7: `hashTable` is stream 1's blind table oracle

The plain packet hash `hashTable P` (S0) and the table oracle of stream 1 behind the blind adapter,
`hashOfBlind (forget (tableHash P))`, give every program the same law. The proof is
`QMachine.run_eq_of_map` with the state map `(T, book) ↦ fun p => (bitVecEquiv P.wb).symm (T p)`:

* the bijection carries the uniform table of strings to the uniform `BindTable`;
* the gates agree, `the unrouted typed table gate = xorGate (bindFun P Hb)`, because
  `typedTableAnswer` sends the strings that code no packet to `0`, as `bindFun` does;
* the reads agree, and both `extract`s reply `none` (the bookkeeping is forgotten by the map).

Below every closed outer machine the two compositions then have the same law
(`QMachine.run_comp_congr`). S2 uses the bridge at 3→4 (`run_comp_hashTable_eq`) and at 9→10
(`run_comp_tableHash_eq`).

## Main definitions

* `tableToBind`: the state map.

## Main results

* `tableAnswer_eq_bindFun`: the answers of the two tables.
* `run_tableHash_eq_hashTable`, `run_hashTable_eq_tableHash`: the program form.
* `run_comp_hashTable_eq`, `run_comp_tableHash_eq`: below every closed outer machine.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction
open Cslib.Quantum.TableRegister (Table)

attribute [local instance] packetOrder

variable {P : Params}

/-- **The state map of the bridge**: the table of strings read as a `BindTable`; the bookkeeping
is forgotten. -/
def tableToBind (s : Table (fun _ : P.Packet => Fin P.wb → Bool) × Book P.Packet P.wb) :
    P.BindTable :=
  fun p => (bitVecEquiv P.wb).symm (s.1 p)

/-- **The two answers agree**: the table oracle's answer at `decode P.Packet` is `bindFun` of the
table read as a `BindTable`, junk strings included. -/
theorem tableAnswer_eq_bindFun (T : Table fun _ : P.Packet => Fin P.wb → Bool) :
    CompressedOracle.typedTableAnswer (fun _ => Function.Embedding.refl _)
      (RoutedOracle.routedAddr (decode P.Packet) fun _ => false) T = bindFun P (fun p => (bitVecEquiv P.wb).symm (T p)) := by
  funext x
  rw [RoutedOracle.typedTableAnswer_routedAddr]
  unfold bindFun
  cases decode P.Packet x with
  | none => rfl
  | some p => exact ((bitVecEquiv P.wb).apply_symm_apply (T p)).symm

/-- The uniform table of strings, read as a `BindTable`, is the uniform `BindTable`. -/
theorem init_tableToBind :
    (hashTable P).init.eval = (hashOfBlind (forget (tableHash P))).init.eval.map tableToBind := by
  let e : Table (fun _ : P.Packet => Fin P.wb → Bool) ≃ P.BindTable :=
    Equiv.piCongrRight fun _ => (bitVecEquiv P.wb).symm
  have he : ∀ g : Table (fun _ : P.Packet => Fin P.wb → Bool) →
      Table (fun _ : P.Packet => Fin P.wb → Bool) × Book P.Packet P.wb,
      (∀ T, (g T).1 = T) → tableToBind ∘ g = ⇑e := by
    intro g hg
    funext T
    change (fun p => (bitVecEquiv P.wb).symm ((g T).1 p)) = e T
    rw [hg]
    rfl
  change (ProbComp.uniform P.BindTable).eval = _
  dsimp only [hashOfBlind, adapt, forget, QMachine.mapReply, tableHash, TableOracle]
  rw [ProbComp.eval_map, PMF.map_comp, he _ fun _ => rfl, ProbComp.eval_uniform,
    ProbComp.eval_uniform]
  convert (Cslib.Probability.PMF.uniformOfFintype_map_equiv e).symm using 3

/-- **The activations agree up to the state map**: every activation of `hashTable P` from the
mapped state is the activation of the adapted table oracle, with its final state mapped. -/
theorem handle_tableToBind (q : HashQ P)
    (s : Table (fun _ : P.Packet => Fin P.wb → Bool) × Book P.Packet P.wb) :
    (fun x => (x.1, tableToBind x.2)) <$>
        ((hashOfBlind (forget (tableHash P))).handle q).run s =
      ((hashTable P).handle q).run (tableToBind s) := by
  cases q with
  | query =>
    have hL : (fun x => (x.1, tableToBind x.2)) <$>
          ((hashOfBlind (forget (tableHash P))).handle .query).run s =
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨bits P.Packet + P.wb, Function.Embedding.inr,
          .unitary (xorGate (CompressedOracle.typedTableAnswer (fun _ => Function.Embedding.refl _)
      (RoutedOracle.routedAddr (decode P.Packet) fun _ => false) s.1))⟩))
          fun _ => pure ((), tableToBind s) := rfl
    have hR : ((hashTable P).handle .query).run (tableToBind s) =
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨bits P.Packet + P.wb, Function.Embedding.inr,
          .unitary (xorGate (bindFun P (tableToBind s)))⟩))
          fun _ => pure ((), tableToBind s) := rfl
    rw [hL, hR, tableAnswer_eq_bindFun]
    rfl
  | read p => rfl
  | extract t => rfl

variable {W β : Type} [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **D7, the program form**: every program runs against the adapted table oracle as against
`hashTable P`. -/
theorem run_tableHash_eq_hashTable (Y : ProbOracleComp (HashPorts P W) β)
    (σ : DeviceState (Wires.card W) Ref Unit) :
    (hashOfBlind (forget (tableHash P))).run Y σ = (hashTable P).run Y σ :=
  QMachine.run_eq_of_map _ _ tableToBind init_tableToBind handle_tableToBind Y σ

/-- **D7, the program form**, the other way round. -/
theorem run_hashTable_eq_tableHash (Y : ProbOracleComp (HashPorts P W) β)
    (σ : DeviceState (Wires.card W) Ref Unit) :
    (hashTable P).run Y σ = (hashOfBlind (forget (tableHash P))).run Y σ :=
  (run_tableHash_eq_hashTable Y σ).symm

variable {OA ιE : Type} [Wires OA] {LE : ιE → Type} {E : ιE → Type} {WZ α : Type} [Wires WZ]

/-- **D7 below a closed outer machine** (step 3→4): replacing `hashTable P` by the adapted table
oracle below `M` does not change the law. -/
theorem run_comp_hashTable_eq (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.comp (hashTable P)).run Z ρ = (M.comp (hashOfBlind (forget (tableHash P)))).run Z ρ :=
  QMachine.run_comp_congr M (fun Y σ => run_hashTable_eq_tableHash Y σ) Z ρ

/-- **D7 below a closed outer machine** (step 9→10): replacing the adapted table oracle by
`hashTable P` below `M` does not change the law. -/
theorem run_comp_tableHash_eq (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.comp (hashOfBlind (forget (tableHash P)))).run Z ρ = (M.comp (hashTable P)).run Z ρ :=
  (run_comp_hashTable_eq M Z ρ).symm

end QromOT.BatchOTq.Sender.Bridge
