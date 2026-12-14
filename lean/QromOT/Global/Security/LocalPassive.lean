import QromOT.Security.FiatShamir.Passive.Cases
import QromOT.Global.Receiver.PublicCaller

/-! # The passive batch OT reduction for a routed global caller -/
noncomputable section
namespace QromOT.BatchOT.Global.OTLocalPassive
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOT.Passive
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty P.RowPub] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]
variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem flat (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (fmt : HonestFormat P) (tails : BothTails P H) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (mainCost P)) Y Q) :
    |(((W₀P P encS keyS).run Y ρ).toOuterMeasure E).toReal -
        (((SimP.WidP P encS H κ).run Y ρ).toOuterMeasure E).toReal| ≤
      εP P S H Q Q +
        |((((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).left κ)).run Y ρ).toOuterMeasure E).toReal -
         ((((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).right κ)).run Y ρ).toOuterMeasure E).toReal| := by
  have onto := Proofs.outOntoOfSound S
  have a := Dec.step1P encS keyS H S hk he fmt Y ρ E
  have b := Tails.step3P encS keyS H he S.pad_two Y ρ E
  have d := Oracle.step5P H encS keyS onto Y hq ρ E
  rw [Prog.step0bP encS keyS H S.pad_two Y ρ,Dec.step1bP encS keyS H Y ρ] at a
  rw [Tails.step4P encS keyS H tails onto Y ρ,Oracle.step5aP H encS keyS Y ρ] at b
  rw [Prog.step6P encS keyS H Y ρ,SimP.pouter_h6_eq_widP encS keyS H κ Y ρ] at d
  rw [Key.R0P_comp_left_run encS keyS H Y ρ κ,Key.R0P_comp_right_run encS keyS H Y ρ κ]
  unfold εP
  obtain ⟨al,ar⟩ := abs_le.mp a
  obtain ⟨bl,br⟩ := abs_le.mp b
  obtain ⟨dl,dr⟩ := abs_le.mp d
  have e := abs_le.mp (le_refl |(((POuter P encS keyS H (PCfg.h1b P)).run Y ρ).toOuterMeasure E).toReal -
    (((POuter P encS keyS H (PCfg.h2 P)).run Y ρ).toOuterMeasure E).toReal|)
  exact abs_le.mpr ⟨by linarith [e.1,e.2], by linarith [e.1,e.2]⟩

open FS FS.ReceiverExchange

/-- The same four-port caller is linked to the two endpoints and the two
sides of the one-challenge key game. -/
theorem four_round (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (fmt : HonestFormat P) (tails : BothTails P H) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (outerPrice true)) Y Q) :
    let D := (PassiveExchange.adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    let R := Key.R0P P encS keyS H
    |(((PassiveExchange.real encS keyS κ).run Y ρ).toOuterMeasure E).toReal -
        (((D.comp (SimP.WidP P encS H κ)).run Y ρ).toOuterMeasure E).toReal| ≤
      εP P S H Q Q +
        |(((D.comp (R.comp ((Sender.KeyGame P keyS).left κ))).run Y ρ).toOuterMeasure E).toReal -
         (((D.comp (R.comp ((Sender.KeyGame P keyS).right κ))).run Y ρ).toOuterMeasure E).toReal| := by
  intro D R
  have pm : lowerPrice (P := P) true = mainCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  rw [← PassiveExchange.wrappedRun encS keyS κ,PassiveExchange.wrapped]
  simp only [QMachine.run_comp]
  exact flat encS keyS H S hk he fmt tails κ _ _ E (pm ▸ PassiveExchange.linkPrice true Y hq)

end QromOT.BatchOT.Global.OTLocalPassive
