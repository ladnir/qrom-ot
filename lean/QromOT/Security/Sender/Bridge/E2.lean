module

public import QromOT.Security.Sender.Bridge.E1

/-!
# E2 at the sender's packet-hash interface (steps 5 and 8)

The upstream E2 (`prob_extractRO_lateDisagree_le`) below a closed outer machine `M` that calls the packet
hash: in the blind composite with the extractable oracle, the oracle's bookkeeping ends with `bad`
raised with probability at most `ε₂ = extractErr₂ P.wb q r`, where `q` bounds the packet-hash
queries and reads of `(M.host WZ).link Z` and `r` its reads.

The route: `Receiver.Rows.runState_comp` passes to the program that draws `M`'s initial state and
runs `Z` against the hosted `M`, against the adapted oracle, with the oracle's final state on the
right; `runState_hashOfBlind` translates it into a blind program against `forget` of the oracle;
the budgets of the link carry over to that program (it is the link before `Prod.fst`), then
through the translation; then the cslib E2 applies.

`hashBook` names the oracle's bookkeeping in a final state of the composite, so that S2 can state
its invariant `mark → bad` against `(hashBook s).bad`.

## Main definitions

* `hashBook`: the oracle's bookkeeping in a state of a composite.

## Main results

* `succProbability_hashBook_bad_le`: E2 for the blind composite.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction Cslib.Crypto

attribute [local instance] packetOrder

variable {P : Params}

/-- **The oracle's bookkeeping** in a state `(s_M, b)` of a composite of an outer machine with the
(adapted) extractable oracle, whose state is its `Book`. -/
abbrev hashBook {σ : Type} (s : σ × Book P.Packet P.wb) : Book P.Packet P.wb :=
  s.2

variable {OA ιE : Type} [Wires OA] {LE : ιE → Type} {E : ιE → Type} {WZ α : Type}
  [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **E2 at the packet-hash interface**: below a closed outer machine `M` whose link with the
program makes at most `q` packet-hash queries and reads, `r` of them reads, the blind composite
with the extractable oracle ends with the oracle's `bad` raised with probability at most
`ε₂ = extractErr₂ P.wb q r`. -/
theorem succProbability_hashBook_bad_le (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) {q r : ℕ}
    (hq : OracleComp.IsCostBounded (portCost hashCost) ((M.host WZ).link Z) q)
    (hr : OracleComp.IsCostBounded (portCost hashReadCost) ((M.host WZ).link Z) r) :
    Game.succProbability ((((M.comp (hashOfBlind (forget (extractableHash P)))).runState Z ρ).map
      fun x => (hashBook x.2).bad)) ≤ extractErr₂ P.wb q r := by
  have hY : (M.host WZ).link Z = Prod.fst <$>
      (ProbOracleComp.sample M.init >>= fun s => (M.host WZ).runFrom Z s) :=
    (map_bind _ _ _).symm
  rw [hY, OracleComp.isCostBounded_map_iff] at hq hr
  rw [Receiver.Rows.runState_comp, PMF.map_comp, runState_hashOfBlind]
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, coe_extractErr₂]
  erw [bad_eq_lateDisagree]
  refine (prob_extractRO_lateDisagree_le (decode P.Packet) _ (isCostBounded_liftHash_cost _ hq)
    (isCostBounded_liftHash_readCost _ hr) _).trans_eq ?_
  ring

end QromOT.BatchOTq.Sender.Bridge
