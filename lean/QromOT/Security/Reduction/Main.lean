/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import QromOT.Security.Reduction.Realize
import QromOT.Security.Receiver.Case
import QromOT.Security.Sender.Case.Final
import QromOT.Security.Passive.Case.Final
import QromOT.Security.Passive.SimP.Both

/-!
# The batch OT realizes `fbatchOT` up to the key game: the generic theorem

`batchOT_realizesUpTo` instantiates `batchOT_realizesUpTo_of_cases` (`Final/Realize.lean`) with the
four proved case theorems:

* `Receiver.Case.receiverCase` (corrupt receiver, `C = {1}`);
* `Sender.Case.senderCase` (corrupt sender, `C = {0}`), with the pad law `S.pad_two`;
* `Passive.Case.passiveCase` (no party corrupted, `C = ∅`);
* `Passive.SimP.bothCase` (both corrupted, `C = univ`).

It stays generic in the parameters `P`, the samplers `encS`, `keyS`, the simulator data `scfg` and
row hiding `H`. The encryption-coin law is shared by the receiver and passive cases.

`Sender/Case/Final.lean` is not a module, so neither is this file.

## Main results

* `batchOT_realizesUpTo`.
-/

namespace QromOT.BatchOTq.Final

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.Passive Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open OracleComp (IsQueryBounded)

variable {P : Params} [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The batch OT realizes `fbatchOT` up to the key game** (generic in `P`, `encS`, `keyS`,
`scfg` and `H`).

`batchOT P encS keyS` realizes `fbatchOT P` with the simulator `idealAdvC A (simAll …)`, the
reduction `redC keyS A (fun _ => redSel …)` to the single game `KeyGame P keyS`, the overheads
`simPoly (simConst P ck ce)` and `redPoly (redConst P ck ce)`, and the error

`ε pA pZ κ = (εR Q Q)⁺ + (εS Q Q)⁺ + (εP Q Q)⁺`,  where `Q = (pA κ + 1) + pZ κ · (pA κ + 2)`

(`countPoly pA pZ` evaluated at `κ`; `x⁺` is `Real.toNNReal x`), and, with `Qm = Qb = Q`:

* corrupt receiver (`receiverBound P H`):
  `εR = 4 Qb/√|Salt| + |Row| · 2 · √(paperL Qm) · (τ + √(Qm/|Pad|)) + 4 Qm/√|OutSalt|
       + 2 Qm/√|OddL|`;
* corrupt sender (`senderBound P pz ps pr`):
  `εS = 4 Qm/√|Seed| + 2 Qm · √(firstCover)/√|FirstNonce| + 2 · extractErr₁ wb (Qb + 1)
       + 2 · extractErr₂ wb (Qb + 1) 1 + pz + ps + pr`;
* passive (`εP P S H`):
  `εP = S.decFail + |Row| · 2 τ + 2 Qm/√|{Δ // π Δ = 1}|`.

Here `τ = H.τ` is the row-hiding advantage. On top of `ε`, the theorem bounds each distinguishing
advantage by the key-game term `(KeyGame P keyS).adv` of the reduction (Module-LWE).

**Hypotheses.**
* `S : P.Sound` (its `pad_two` is the sender's pad law);
* `hk : keyS.eval = P.keyLaw`, `he : encS.eval = P.encLaw` (the coin laws; `he` serves both the
  receiver and the passive case);
* `hfmt : HonestFormat P`, `hboth : BothTails P H`;
* `hrows : ∀ i, i ∈ scfg.rows`, `hsolve : scfg.solve.Correct`;
* `hz : ZeroBound P pz`, `hs : SepBound P ps`, `hr : RankBound P pr`;
* `hck : IsQueryBounded keyS ck`, `hce : IsQueryBounded encS ce` (the samplers' query bounds);
* the eight `Nonempty` instances. -/
theorem batchOT_realizesUpTo (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (H : RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (hboth : BothTails P H)
    (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)
    {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps) (hr : RankBound P pr)
    {ck ce : ℕ} (hck : IsQueryBounded keyS ck) (hce : IsQueryBounded encS ce) :
    QRealizesUpTo (batchOT P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty))
      (simPoly (simConst P ck ce))
      (εAll (Receiver.Case.receiverBound P H) (Sender.Case.senderBound P pz ps pr)
        (Passive.εP P S H))
      (fun _ : Fin 1 => Sender.KeyGame P keyS)
      (fun A => idealAdvC A (simAll P encS keyS scfg H))
      (fun A _ => redC keyS A (fun _ => redSel P encS keyS scfg H))
      (redPoly (redConst P ck ce)) :=
  batchOT_realizesUpTo_of_cases encS keyS scfg H
    (Receiver.Case.receiverCase encS keyS he H)
    (Sender.Case.senderCase encS keyS scfg S.pad_two hrows hsolve hz hs hr)
    (Passive.Case.passiveCase encS keyS H S hk he hfmt hboth)
    (Passive.SimP.bothCase P encS keyS) hck hce

end QromOT.BatchOTq.Final
