module

public import QromOT.Security.Passive.Case.Chain
public import QromOT.Security.Passive.Tails.Step3

/-!
# The passive chain with step 3 discharged

Step 3 (P1 (d), `Tails.step3P_exec`) has landed: `|h2 − h3| ≤ |Row| · 2 τ` on the passive
environment composite, under the encryption-coin law and `P.Sound`'s `pad_two`. This file turns it
into the hypothesis (H3) of `passiveCase_of_steps`, so that only (H4) and `OutOnto P` remain. It is
kept apart from `Case/Chain.lean` so that the chain does not depend on the files of P1 (d) while
they are written.

## Main results

* `envLeP_h2_h3`: (H3), from `Tails.step3P_exec`.
* `passiveCase_of_step4`: `PassiveCase` for `simP` and `R0P` with the bound `εP S H`, given (H4)
  and `OutOnto P`.
* `passiveCase_qAdvantage_le_of_step4`: the same as a bound on `qAdvantage`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Case

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOTq.Passive
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **(H3) holds**: `Tails.step3P_exec` in the form `EnvLeP`. -/
theorem envLeP_h2_h3 (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (he : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0) :
    EnvLeP P (POuter P encS keyS H (PCfg.h2 P)) (POuter P encS keyS H (PCfg.h3 P))
      (Fintype.card P.Row * (2 * H.τ)) :=
  fun _ _ _ A κ _ _ _ _ _ _ Z ρ S => Tails.step3P_exec encS keyS H he hpad A κ Z ρ S

variable [Nonempty P.RowPub]

/-- **The passive case from step 4**: `PassiveCase` for `simP P encS H` and `R0P P encS keyS H`
with the bound `εP S H`, given `S : P.Sound`, the coin laws, `HonestFormat P`, `OutOnto P` and
(H4) `h3 = h4`. -/
theorem passiveCase_of_step4 (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (hO : OutOnto P)
    (h4 : EnvEqP P (POuter P encS keyS H (PCfg.h3 P)) (POuter P encS keyS H (PCfg.h4 P))) :
    PassiveCase P encS keyS (fun _ => SimP.simP P encS H) (fun _ => Key.R0P P encS keyS H)
      (εP P S H) :=
  passiveCase_of_steps encS keyS H S hk he hfmt hO (envLeP_h2_h3 encS keyS H he S.pad_two) h4

/-- **The passive chain as an advantage bound, from step 4**: at the polynomial budgets `pA`,
`pZ`, the advantage against `simP` with no party corrupted is at most `εP S H Q Q` plus the gap of
`R0P` against the key game at `{true}`, where `Q = (countPoly pA pZ).eval κ`. -/
theorem passiveCase_qAdvantage_le_of_step4 {encS : ProbComp P.EncCoins}
    {keyS : ProbComp P.KeyCoins} {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
    {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
    {pZ : Polynomial ℕ} (H : RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw) (hfmt : HonestFormat P)
    (hO : OutOnto P)
    (h4 : EnvEqP P (POuter P encS keyS H (PCfg.h3 P)) (POuter P encS keyS H (PCfg.h4 P)))
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A (fun _ => SimP.simP P encS H)) ∅ Z κ z : ℝ) ≤
      εP P S H ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| :=
  passiveCase_qAdvantage_le
    (passiveCase_of_step4 encS keyS H S hk he hfmt hO h4) hA hZ κ z

end QromOT.BatchOTq.Passive.Case
