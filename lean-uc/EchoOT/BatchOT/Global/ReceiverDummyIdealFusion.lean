import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import EchoOT.BatchOT.Global.ReceiverDummyIdealPorts

/-! # Moving a public oracle client across the lifted ideal simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyIdeal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {n : ℕ} {In Out N B G C Z Y R T : Type} {LG : G → Type} {GS : G → Type}
  {LC : C → Type} {CS : C → Type} {LP : Fin n × In → Type} {LN : N → Type}
  {LB : B → Type} {LZ : Z → Type} {V O D : Type}

private abbrev Raw (V : Type) (LN : N → Type) (LG : G → Type) (R : Type) (GS : G → Type) :=
  QPorts V (Sum.elim LN LG) (netSpec N R ⊕ₒ GS)

private abbrev Enriched (V : Type) (LP : Fin n × In → Type) (LN : N → Type) (LG : G → Type)
    (LC : C → Type) (Out R : Type) (GS : G → Type) (CS : C → Type) :=
  QPorts V (Sum.elim (Sum.elim LP LN) (Sum.elim LG LC)) (protocolSpec n In Out N R ⊕ₒ (GS ⊕ₒ CS))

private def incl : (q : QOp V ⊕ (Σ j, Sum.elim LN LG j ↪ V)) →
    ProbOracleComp (Enriched V LP LN LG LC Out R GS CS) (Raw V LN LG R GS q)
  | .inl op => ProbOracleComp.query (spec := Enriched V LP LN LG LC Out R GS CS) (.inl op)
  | .inr ⟨.inl q,e⟩ => ProbOracleComp.query (spec := Enriched V LP LN LG LC Out R GS CS) (.inr ⟨.inl (.inr q),e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := Enriched V LP LN LG LC Out R GS CS) (.inr ⟨.inr (.inl g),e⟩)

private theorem widenLift_handle (S : QMachine O (Sum.elim LB LG) (netSpec B T ⊕ₒ GS) LN (netSpec N R))
    (q : N) (s : S.State) :
    (((widen (CS := CS) (LC := LC) S).gLiftAdversary (LP := LP) (Out := Out)).handle (.inl (.inr q))).run s =
      ProbOracleComp.simulate incl ((S.handle q).run s) := by
  rw [QMachine.gLiftAdversary_handle_adv]
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ ((S.handle q).run s)) = _
  rw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun k => ProbOracleComp.simulate k ((S.handle q).run s))
  funext r
  rcases r with op | ⟨u|g,e⟩ <;> exact ProbOracleComp.simulate_query _ _

private theorem incl_wires {V' α : Type} (e : V ↪ V')
    (p : ProbOracleComp (Raw V LN LG R GS) α) :
    ProbOracleComp.simulate (wireMap e) (ProbOracleComp.simulate (incl (LP := LP) (LC := LC) (CS := CS) (Out := Out)) p) =
      ProbOracleComp.simulate incl (ProbOracleComp.simulate (wireMap e) p) := by
  rw [ProbOracleComp.simulate_simulate,ProbOracleComp.simulate_simulate]
  apply congrArg (fun k => ProbOracleComp.simulate k p)
  funext r
  rcases r with op | ⟨u|g,f⟩ <;> exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem pass_setup (S : QMachine O (Sum.elim LB LG) (netSpec B T ⊕ₒ GS) LN (netSpec N R))
    (g : G) (s : S.State) : ((S.passRight.handle (.inr g)).run s) =
      (fun a => (a,s)) <$> ProbOracleComp.query (spec := Raw (O ⊕ LG g) LB LG T GS)
        (.inr ⟨.inr g,Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

private theorem below_lift (S : QMachine O (Sum.elim LB LG) (netSpec B T ⊕ₒ GS) LN (netSpec N R))
    {Lex α : Type} (f : (D ⊕ O) ⊕ Lex ↪ V) (p : ProbOracleComp (Raw (D ⊕ Lex) LN LG R GS) α) (s : S.State) :
    ((((widen (LC := LC) (CS := CS) S).gLiftAdversary (LP := LP) (Out := Out)).below D f).runFrom
      (ProbOracleComp.simulate incl p) s) =
        ProbOracleComp.simulate incl ((S.passRight.below D f).runFrom p s) := by
  let Sf := (widen (LC := LC) (CS := CS) S).gLiftAdversary (LP := LP) (Out := Out)
  refine (Machine.runFrom_simulate_left (Sf.below D f) (S.passRight.below D f) _root_.id incl incl (fun q st => ?_) p s).trans (by simp)
  rcases q with op | ⟨j|g,e⟩
  · erw [Machine.runFrom_query,QMachine.below_handle_inl,QMachine.below_handle_inl,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
    simp [incl]
  · erw [Machine.runFrom_query,QMachine.below_handle_inr,QMachine.below_handle_inr,widenLift_handle]
    exact (incl_wires _ _).trans (by simp [QMachine.passRight])
  · erw [Machine.runFrom_query,QMachine.below_handle_inr,QMachine.below_handle_inr,
      QMachine.gLiftAdversary_handle_setup, pass_setup]
    simp only [ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,wireMap, incl]
    simp

/-- Enlarging the composed simulator's public imports, then lifting it past
the party and setup ports, is identical to composing the two lifted machines. -/
theorem fusion (A : QMachine D (Sum.elim LN LG) (netSpec N R ⊕ₒ GS) LZ (netSpec Z Y))
    (S : QMachine O (Sum.elim LB LG) (netSpec B T ⊕ₒ GS) LN (netSpec N R)) :
    (widen (LC := LC) (CS := CS) (A.comp S.passRight)).gLiftAdversary (LP := LP) (Out := Out) =
      ((widen (LC := LC) (CS := CS) A).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((widen (LC := LC) (CS := CS) S).gLiftAdversary (LP := LP) (Out := Out)) := by
  have key : ∀ q (st : A.State × S.State),
      (((widen (LC := LC) (CS := CS) (A.comp S.passRight)).gLiftAdversary (LP := LP) (Out := Out)).handle q).run st =
      (((((widen (LC := LC) (CS := CS) A).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((widen (LC := LC) (CS := CS) S).gLiftAdversary (LP := LP) (Out := Out))).handle q).run st) := by
    rintro ((p|z)|g) st
    · erw [QMachine.gLiftAdversary_handle_party]
    · rw [widenLift_handle]
      erw [QMachine.comp_handle_run_below,QMachine.comp_handle_run_below,widenLift_handle,
        ProbOracleComp.simulate_map,below_lift]
      rfl
    · erw [QMachine.gLiftAdversary_handle_setup]
  exact congrArg (QMachine.mk (A.State × S.State) (A.comp S.passRight).init) (funext fun q => funext (key q))

end EchoOT.BatchOT.Global.ReceiverDummyIdeal
