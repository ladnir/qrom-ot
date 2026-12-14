/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import EchoOT.BatchOTq.Sender.Bridge.MarkBound
import EchoOT.BatchOTq.Sender.Mark.Ghost

/-!
# `Pr[mark] ≤ ε₂` with the erase hypothesis discharged (steps 5 and 8)

`succProbability_mark_le` (`MarkBound.lean`) bounds the probability of the ghost `mark` in the full
composite `(SFix kn cfg).comp (hashOf (extractableHash P))` by `extractErr₂ P.wb (Qb + 1) 1`, under
the erase hypothesis `hM` for a map `g`. S2(a) proves `hM` for `SFix kn cfg` with
`kn.consistent = false` and `g = Mark.erase` (`Mark.ghost_hM`). This file plugs it in, and states
the two instances of the chain: hybrid 4 (`h3`, step 5) and hybrid 8 (`h8`, step 8), in the general
form and in the form of the environment composite, where the program is the adversary layer's
link `(((A κ {0}).liftRight …).host WZ).link Z`, run from `zeroExtend ρ (Wires.card (A.Reg κ))`.

This file imports `Sender/Mark/Ghost.lean`, a non-module file, so it is not a module either.

## Main results

* `succProbability_mark_le_ghost`: `Pr[mark] ≤ ε₂` for every `kn` with `consistent = false`.
* `succProbability_mark_le_h3`, `succProbability_mark_le_h8`: at `h3` and `h8`.
* `succProbability_mark_le_h3_env`, `succProbability_mark_le_h8_env`: the same on the program and
  start state of the environment composite of `SenderCase`.
-/

namespace EchoOT.BatchOTq.Sender.Bridge

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender Cslib Cslib.Quantum Cslib.Crypto
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction EchoOT.BatchOT.CorruptSender

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  {α : Type}

section General

variable {W : Type} [Wires W]

/-- **`Pr[mark] ≤ ε₂` for the knobs with `consistent = false`**: `succProbability_mark_le` with
`g = Mark.erase` and the erase hypothesis `Mark.ghost_hM`. -/
theorem succProbability_mark_le_ghost (kn : Knobs) (hkn : kn.consistent = false) (cfg : HybCfg)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) (ρ : DeviceState (Wires.card W) Ref Unit)
    {Qb : ℕ} (hY : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb) :
    Game.succProbability ((((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).runState
      Y ρ).map fun x => x.2.1.mark) ≤ extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le keyS scfg kn cfg Mark.erase (Mark.ghost_hM scfg keyS kn hkn cfg) Y ρ hY

/-- **Hybrid 4** (`h3`, step 5): `Pr[mark] ≤ ε₂` in the full composite. -/
theorem succProbability_mark_le_h3 (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) {Qb : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb) :
    Game.succProbability ((((SFix P keyS scfg HybCfg.h3.knobs HybCfg.h3).comp
      (hashOf (extractableHash P))).runState Y ρ).map fun x => x.2.1.mark) ≤
        extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le_ghost keyS scfg HybCfg.h3.knobs rfl HybCfg.h3 Y ρ hY

/-- **Hybrid 8** (`h8`, step 8): `Pr[mark] ≤ ε₂` in the full composite. -/
theorem succProbability_mark_le_h8 (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) {Qb : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb) :
    Game.succProbability ((((SFix P keyS scfg HybCfg.h8.knobs HybCfg.h8).comp
      (hashOf (extractableHash P))).runState Y ρ).map fun x => x.2.1.mark) ≤
        extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le_ghost keyS scfg HybCfg.h8.knobs rfl HybCfg.h8 Y ρ hY

end General

section Env

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
  {WZ : Type} [Wires WZ]

/-- **Hybrid 4 on the environment composite**: the program is the adversary layer's link of `Z`,
run from `zeroExtend ρ (Wires.card (A.Reg κ))`, as in `Mark.step5_le_mark`. -/
theorem succProbability_mark_le_h3_env
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) {Qb : ℕ}
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb) :
    Game.succProbability ((((SFix P keyS scfg HybCfg.h3.knobs HybCfg.h3).comp
      (hashOf (extractableHash P))).runState
        ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
          WZ).link Z) (zeroExtend ρ (Wires.card (A.Reg κ)))).map fun x => x.2.1.mark) ≤
      extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le_h3 keyS scfg _ _ hQb

/-- **Hybrid 8 on the environment composite**: the program is the adversary layer's link of `Z`,
run from `zeroExtend ρ (Wires.card (A.Reg κ))`, as in `Mark.step8_le_mark`. -/
theorem succProbability_mark_le_h8_env
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) {Qb : ℕ}
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb) :
    Game.succProbability ((((SFix P keyS scfg HybCfg.h8.knobs HybCfg.h8).comp
      (hashOf (extractableHash P))).runState
        ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
          WZ).link Z) (zeroExtend ρ (Wires.card (A.Reg κ)))).map fun x => x.2.1.mark) ≤
      extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le_h8 keyS scfg _ _ hQb

end Env

end EchoOT.BatchOTq.Sender.Bridge
