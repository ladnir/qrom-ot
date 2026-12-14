module

public import EchoOT.BatchOTq.Passive.Case.Tails
public import EchoOT.BatchOTq.Passive.Tails.Step4

/-!
# The passive case (`C = ∅`)

With no party corrupted, `batchOT` emulates `fbatchOT` with the simulator `simP P encS H`, up to

`εP S H Qm Qb = S.decFail + |Row| · 2 τ + 2 Qm/√|{Δ // π Δ = 1}|`

plus the gap of the reduction `R0P P encS keyS H` against the key game `KeyGame P keyS`.

Every step of the chain is proved: step 3 by `Tails.step3P_exec` (through `envLeP_h2_h3`), step 4
by `Tails.step4P_exec` (under `BothTails P H` and `OutOnto P`), and `OutOnto P` from `P.Sound` by
the vendored `outOntoOfSound`. The hypotheses left are `P.Sound`, the coin laws, `HonestFormat P`
and `BothTails P H` (with row hiding `H` itself).

## Main results

* `envEqP_h3_h4`: (H4), from `Tails.step4P_exec`.
* `passiveCase`: `PassiveCase` for `simP` and `R0P` with the bound `εP S H`.
* `passiveCase_qAdvantage`: the same as a bound on `qAdvantage` at the polynomial budgets.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Case

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **(H4) holds**: `Tails.step4P_exec` in the form `EnvEqP`. -/
theorem envEqP_h3_h4 (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (hboth : BothTails P H) (honto : OutOnto P) :
    EnvEqP P (POuter P encS keyS H (PCfg.h3 P)) (POuter P encS keyS H (PCfg.h4 P)) :=
  fun _ _ _ A κ _ _ _ _ _ _ Z ρ => Tails.step4P_exec encS keyS H hboth honto A κ Z ρ

variable [Nonempty P.RowPub]

/-- **The passive case**: with no party corrupted, `PassiveCase` holds for the simulator
`simP P encS H` and the reduction `R0P P encS keyS H` with the bound `εP S H`, given `P.Sound`, the
coin laws `hk`, `he`, `HonestFormat P` and `BothTails P H`. -/
theorem passiveCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (hboth : BothTails P H) :
    PassiveCase P encS keyS (fun _ => SimP.simP P encS H) (fun _ => Key.R0P P encS keyS H)
      (εP P S H) :=
  passiveCase_of_step4 encS keyS H S hk he hfmt (Proofs.outOntoOfSound S)
    (envEqP_h3_h4 encS keyS H hboth (Proofs.outOntoOfSound S))

/-- **The passive case as an advantage bound**: for an adversary with call budget `pA` and an
environment with call budget `pZ`, the environment's advantage in telling the real execution from
the ideal one with `simP`, with no party corrupted, is at most `εP S H Q Q` plus the gap of `R0P`
against the key game at the event `{true}`, where `Q = (countPoly pA pZ).eval κ`. -/
theorem passiveCase_qAdvantage {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv}
    {pA : Polynomial ℕ}
    {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
    {pZ : Polynomial ℕ} (H : RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw) (hfmt : HonestFormat P)
    (hboth : BothTails P H) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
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
  passiveCase_qAdvantage_le (passiveCase encS keyS H S hk he hfmt hboth) hA hZ κ z

end EchoOT.BatchOTq.Passive.Case
