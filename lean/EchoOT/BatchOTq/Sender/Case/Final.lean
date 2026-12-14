/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import EchoOT.BatchOTq.Sender.Case.Chain
import EchoOT.BatchOTq.Sender.Mark.Agree
import EchoOT.BatchOTq.Sender.Bridge.MarkGhost

/-!
# The corrupt-sender case, closed

`senderCase_of_steps` (`Chain.lean`) proves `SenderCase` for `simS` and `R0` from four steps in
fixed forms. This file proves them and plugs them in:

* steps 4b and 8b (`EnvEq`) are `Mark.step4b` and `Mark.step8b`;
* steps 5 and 8 (`EnvMarkLe`) are `Mark.step5_le_mark` and `Mark.step8_le_mark`, which bound the
  gap by `Pr[mark]`, followed by `Bridge.succProbability_mark_le_h3_env` and
  `Bridge.succProbability_mark_le_h8_env`, which bound `Pr[mark]` by `ε₂ (Qb + 1) 1`.

This file imports non-module files, so it is not a module either.

## Main results

* `step4b_envEq`, `step8b_envEq`: steps 4b and 8b in the form `EnvEq`.
* `step5_envMarkLe`, `step8_envMarkLe`: steps 5 and 8 in the form `EnvMarkLe`.
* `senderCase`: `SenderCase` for `simS` and `R0` with the bound `senderBound P pz ps pr`.
* `senderCase_qAdvantage_le`: the same as a bound on `qAdvantage` at the polynomial budgets.
-/

namespace EchoOT.BatchOTq.Sender.Case

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction
  EchoOT.BatchOTq.Sender.Back EchoOT.BatchOTq.Sender.Bridge

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-! ### The four steps -/

section Steps

variable (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- **Step 4b** (H4b): at hybrid 4 (`h3`), the full composite runs as the blind one. -/
theorem step4b_envEq : EnvEq P (full P keyS scfg HybCfg.h3) (blind P keyS scfg HybCfg.h3) := by
  intro _ _ _ A κ _ _ _ _ _ _ Z ρ
  exact Mark.step4b scfg keyS A κ Z ρ

/-- **Step 8b** (H8b): at hybrid 8 (`h8`), the full composite runs as the blind one. -/
theorem step8b_envEq : EnvEq P (full P keyS scfg HybCfg.h8) (blind P keyS scfg HybCfg.h8) := by
  intro _ _ _ A κ _ _ _ _ _ _ Z ρ
  exact Mark.step8b scfg keyS A κ Z ρ

/-- **Step 5** (H5): the full composites of `h3` and `h5` are within `ε₂ (Qb + 1) 1`, the gap
bounded by hybrid 4's `Pr[mark]` and that by E2. -/
theorem step5_envMarkLe :
    EnvMarkLe P (full P keyS scfg HybCfg.h3) (full P keyS scfg HybCfg.h5) := by
  intro _ _ _ A κ _ _ _ _ _ _ Z ρ S _ hQb
  exact (Mark.step5_le_mark keyS scfg A κ Z ρ S).trans
    (NNReal.coe_le_coe.mpr (Bridge.succProbability_mark_le_h3_env keyS scfg A κ Z ρ hQb))

/-- **Step 8** (H8): the full composites of `h7` and `h8` are within `ε₂ (Qb + 1) 1`, the gap
bounded by hybrid 8's `Pr[mark]` and that by E2. -/
theorem step8_envMarkLe :
    EnvMarkLe P (full P keyS scfg HybCfg.h7) (full P keyS scfg HybCfg.h8) := by
  intro _ _ _ A κ _ _ _ _ _ _ Z ρ S _ hQb
  exact (Mark.step8_le_mark keyS scfg A κ Z ρ S).trans
    (NNReal.coe_le_coe.mpr (Bridge.succProbability_mark_le_h8_env keyS scfg A κ Z ρ hQb))

end Steps

/-! ### The case -/

section Case

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
  [Nonempty P.OutSalt] [Nonempty P.RowPub]

/-- **The corrupt-sender case**: `SenderCase` holds for the simulator `simS` and the reduction
`R0` with the bound `senderBound P pz ps pr`, given the pad law `hpad`, the class solver's
hypotheses `hrows`, `hsolve`, and the three flag bounds. -/
theorem senderCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (hpad : ∀ x : P.Pad, x + x = 0) (hrows : ∀ i, i ∈ scfg.rows)
    (hsolve : scfg.solve.Correct) {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps)
    (hr : RankBound P pr) :
    SenderCase P encS keyS (fun _ => SimS.simS P keyS scfg) (fun _ => Key.R0 P keyS scfg)
      (senderBound P pz ps pr) :=
  senderCase_of_steps encS keyS scfg hpad hrows hsolve hz hs hr (step4b_envEq keyS scfg)
    (step8b_envEq keyS scfg) (step5_envMarkLe keyS scfg) (step8_envMarkLe keyS scfg)

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv}
  {pA : Polynomial ℕ}
  {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
  {pZ : Polynomial ℕ}

/-- **The corrupt-sender case as an advantage bound**: for an adversary with call budget `pA` and
an environment with call budget `pZ`, the environment's advantage in telling the real execution
from the ideal one with `simS`, with the sender corrupted, is at most `senderBound P pz ps pr Q Q`
plus the gap of the reduction `R0` against the key game at the event `{true}`, where
`Q = (countPoly pA pZ).eval κ`. -/
theorem senderCase_qAdvantage_le (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (hpad : ∀ x : P.Pad, x + x = 0) (hrows : ∀ i, i ∈ scfg.rows)
    (hsolve : scfg.solve.Correct) {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps)
    (hr : RankBound P pr) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A (fun _ => SimS.simS P keyS scfg)) {0} Z κ z : ℝ) ≤
      senderBound P pz ps pr ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0 P keyS scfg).comp ((KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0 P keyS scfg).comp ((KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| :=
  senderCase_qAdvantage_le_of_steps encS keyS scfg hpad hrows hsolve hz hs hr
    (step4b_envEq keyS scfg) (step8b_envEq keyS scfg) (step5_envMarkLe keyS scfg)
    (step8_envMarkLe keyS scfg) hA hZ κ z

end Case

end EchoOT.BatchOTq.Sender.Case
