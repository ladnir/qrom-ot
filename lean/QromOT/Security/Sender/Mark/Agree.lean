import QromOT.Security.Sender.Back.Agree
import CslibFrontier.Crypto.Protocols.UC.Quantum.CompUntilBad
import QromOT.Security.Sender.Bridge.E1
import QromOT.Security.Sender.Statement

/-!
# Steps 5 and 8: identical until `mark`

`step5_agree`: for every back end `bk`,
`QMachine.IdenticalUntilBad (coreHandle scfg ⟨bk, false⟩) (coreHandle scfg ⟨bk, true⟩) Marked`,
over every port, in the general `agree` form.

* **Absorption.** `mark` is sticky: every activation keeps it, as a program identity
  (`coreHandle_markAll`).
* **Agreement.** The two handlers differ only in `backStep`'s `consistent`. Off the decision the
  programs are equal (`netAct_eq_of_not_dec`). At the decision the common prefix is the read and
  the draws of `b`, `ab`; if `core1` is marked, the two back ends go to the bad branch (their
  outcomes keep the mark); otherwise there is no new mark, and `honestDecide`/`simDecide` do not
  depend on `consistent` (`honestDecide_consistent`, `simDecide_consistent`, `backStep_cons_eq`).

The lift through `comp` is `QMachine.advantage_run_comp_le_of_identicalUntilBad` (initial laws equal
by `rfl`: the configurations differ only in `consistent`). In the event form of `SenderCase`
(`abs_run_comp_le_mark`, for every closed `H`), and at the sender's steps (`step5_le_mark`,
`step8_le_mark`), with the program `Y` handed down by the adversary layer:
`Y = (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host WZ).link
Z`, run from `zeroExtend ρ (Wires.card (A.Reg κ))`.
-/

namespace QromOT.BatchOTq.Sender.Mark

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.Back
  QromOT.BatchOTq.Sender.Bridge QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {P : Params}

/-! ### `mark` is sticky, as program identities -/

section Sticky

theorem markAll_eq {α : Type} (r : α × Core P) (h : r.2.mark = true) : markAll r = r := by
  obtain ⟨a, ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩⟩ := r
  dsimp only at h
  subst h
  rfl

theorem mark_upd (via : Option (Flight P)) {c : Core P} (h : c.mark = true) : (upd via c).mark =
    true := by
  cases via <;> exact h

theorem mark_core1 {c : Core P} (h : c.mark = true) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (hh : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) : (core1 c b ab hh f4 y).mark = true := by
  simp [core1, h]

theorem mark_inputCore (x : BatchInput P) {c : Core P} (h : c.mark = true) :
    (inputCore x c).2.mark = true := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  rcases σ' with _ | σ <;> cases x <;> exact h

theorem mark_flight6Core {c : Core P} (h : c.mark = true) (lab : P.Row → P.L) (σ : P.Choice)
    (f6 : P.Flight6) : (flight6Core c lab σ f6).2.mark = true := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold flight6Core
  rcases fin with _ | fin
  · rcases b with _ | b <;> rcases ab with _ | ab
    · exact h
    · exact h
    · exact h
    · dsimp only
      rcases Receiver.output T (Core.sc _ b ab).recv σ (some lab) (some f6) with _ | o <;> exact h
  · exact h

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.Table] in
omit [Nonempty P.OutSeed] in
theorem backStep_markAll (kn : Knobs) {c₁ : Core P} (hc : c₁.mark = true) (s : SimCoins P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    markAll <$> backStep scfg kn c₁ s h f4 σ y = backStep scfg kn c₁ s h f4 σ y := by
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [backStep, map_pure]
    exact congrArg pure (honestDecide_mark _ hc _ _ _ _ _ _)
  · simp only [backStep]
    split_ifs
    · exact simDecide_mark scfg _ hc _ _ _ _ _
    · rw [map_pure]
      exact congrArg pure (honestDecide_mark _ hc _ _ _ _ _ _)
  · exact simDecide_mark scfg _ hc _ _ _ _ _

omit [Nonempty P.Table] in
theorem decision_markAll (kn : Knobs) {c : Core P} (hc : c.mark = true) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    markAll <$> decision scfg kn c h f4 σ y = decision scfg kn c h f4 σ y := by
  rw [decision_eq, map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [map_bind]
  refine congrArg _ (funext fun ab => ?_)
  exact backStep_markAll scfg kn (mark_core1 hc b ab h f4 y) _ h f4 σ y

omit [Nonempty P.OutSeed] in
theorem front3_markAll {c : Core P} (hc : c.mark = true) (h : P.Flight2) (e : Option P.Packet) :
    markAll <$> front3 c h e = front3 c h e := by
  unfold front3
  simp only [map_bind, map_pure]
  refine congrArg _ (funext fun v => ?_)
  exact congrArg pure (markAll_eq _ hc)

theorem leaf_markAll (kn : Knobs) (r : Route P) {c : Core P} (hc : c.mark = true) (a : HAns P) :
    markAll <$> leaf scfg kn r c a = leaf scfg kn r c a := by
  cases r with
  | stall via =>
    simp only [leaf, map_pure]
    exact congrArg pure (markAll_eq _ (mark_upd via hc))
  | ret r =>
    simp only [leaf, map_pure]
    exact congrArg pure (markAll_eq _ hc)
  | f1 =>
    simp only [leaf, map_pure]
    exact congrArg pure (markAll_eq _ hc)
  | f3 via h => exact front3_markAll (mark_upd via hc) h a.1
  | dec via h f4 σ => exact decision_markAll scfg kn (mark_upd via hc) h f4 σ a.2
  | f6 via lab σ f6 =>
    simp only [leaf, map_pure]
    exact congrArg pure (markAll_eq _ (mark_flight6Core (mark_upd via hc) lab σ f6))

theorem netStepC_markAll (kn : Knobs) {c : Core P} (hc : c.mark = true) (nq : NetQ P) (a : HAns P) :
    markAll <$> netStepC scfg kn c nq a = netStepC scfg kn c nq a := by
  rw [netStepC_eq_leaf]
  exact leaf_markAll scfg kn _ hc a

theorem netAct_markAll (kn : Knobs) {c : Core P} (hc : c.mark = true) (nq : NetQ P) {V : Type} :
    markAll <$> netAct (V := V) scfg kn nq c = netAct scfg kn nq c := by
  rw [netAct_eq, map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [map_bind]
  simp only [map_pure]
  conv_rhs => rw [← netStepC_markAll scfg kn hc nq a]
  rw [ProbOracleComp.sample_map, bind_map_left]
  rfl

/-- **`mark` is sticky**: every activation of `coreHandle` keeps the mark of a marked core, as a
program identity. -/
theorem coreHandle_markAll (kn : Knobs) {c : Core P} (hc : c.mark = true) (q : RIdx P) :
    markAll <$> (coreHandle scfg kn q).run c = (coreHandle scfg kn q).run c := by
  rcases q with ⟨i, x⟩ | y | nq
  · rw [coreHandle_party, map_pure]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact congrArg pure (markAll_eq _ hc)
    · simp only [hi, ite_false]
      exact congrArg pure (markAll_eq _ (mark_inputCore x hc))
  · rw [coreHandle_adv, map_pure]
    exact congrArg pure (markAll_eq _ hc)
  · cases nq with
    | deliver i => exact netAct_markAll scfg kn hc _
    | read i => exact netAct_markAll scfg kn hc _
    | inject i m => exact netAct_markAll scfg kn hc _
    | ro q =>
      cases q with
      | mainQuery =>
        rw [coreHandle_main, map_bind]
        simp only [map_pure]
        exact congrArg _ (funext fun _ => congrArg pure (markAll_eq _ hc))
      | bindQuery =>
        rw [coreHandle_bind, map_bind]
        simp only [map_pure]
        exact congrArg _ (funext fun _ => congrArg pure (markAll_eq _ hc))

/-- **Absorption**: from a marked core, every outcome is marked (as a program). -/
theorem absorbMark (kn : Knobs) (q : RIdx P) (c : Core P) (hc : Marked c) :
    ∃ b : ProbOracleComp (HashPorts P (Empty ⊕ RLend P q)) (RSpec P q × {t : Core P // Marked t}),
      (coreHandle scfg kn q).run c = (fun y => (y.1, y.2.val)) <$> b :=
  ⟨(fun y : RSpec P q × Core P =>
      (y.1, (⟨({ y.2 with mark := true } : Core P), rfl⟩ : {t : Core P // Marked t}))) <$>
      (coreHandle scfg kn q).run c, by
    rw [Functor.map_map]
    exact (coreHandle_markAll scfg kn hc q).symm⟩

end Sticky

/-! ### Agreement -/

section Agree

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.Table] in
open Classical in
omit [Nonempty P.OutSeed] in
/-- **Without a new mark, the back end does not read `consistent`.** -/
theorem backStep_cons_eq (bk : BackKind) (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb)
    (hgood : ¬Marked (core1 c b ab h f4 y)) :
    backStep scfg ⟨bk, true⟩ (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y =
      backStep scfg ⟨bk, false⟩ (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y := by
  have hg := hgood
  simp only [Marked, core1, Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
  have hm : ¬(y = h ∧ c.eS ≠ some f4.1) := hg.2
  cases bk
  · simp only [backStep]
    rw [honestDecide_consistent (core1 c b ab h f4 y) _ h f4 σ y c.eS rfl hm]
  · simp only [backStep]
    rw [honestDecide_consistent (core1 c b ab h f4 y) _ h f4 σ y c.eS rfl hm,
      simDecide_consistent scfg (core1 c b ab h f4 y) _ h f4 y c.eS rfl hm]
  · simp only [backStep]
    rw [simDecide_consistent scfg (core1 c b ab h f4 y) _ h f4 y c.eS rfl hm]

open Classical in
/-- **Agreement at the decision**, from any core. -/
theorem agree_decM (bk : BackKind) (nq : NetQ P) (c : Core P) (via : Option (Flight P))
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (hr : route c nq = .dec via h f4 σ)
    {V : Type} :
    ∃ (γ : Type)
      (p : ProbOracleComp (HashPorts P V)
        ((RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // ¬Marked t}) ⊕ γ))
      (b₁ b₂ : γ → ProbOracleComp (HashPorts P V)
        (RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // Marked t})),
      netAct (V := V) scfg ⟨bk, false⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₁ g)
            ∧
      netAct (V := V) scfg ⟨bk, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₂ g)
            := by
  set c' := upd via c
  let β : Type := RoutedNetR (OTOutput P.Output) (NetR P)
  let G : Type := {x : HAns P × (P.Row → ZMod 2) × P.OutSeed // Marked
      (core1 c' x.2.1 x.2.2 h f4 x.1.2)}
  let γ : Type := G ⊕ (β × {t : Core P // Marked t})
  let split : β × Core P → ProbOracleComp (HashPorts P V) ((β × {t : Core P // ¬Marked t}) ⊕ γ) :=
    fun r => if hy : Marked r.2 then pure (.inr (.inr (r.1, ⟨r.2, hy⟩)))
      else pure (.inl (r.1, ⟨r.2, hy⟩))
  let bk' : Knobs → γ → ProbOracleComp (HashPorts P V) (β × {t : Core P // Marked t}) := fun kn =>
    Sum.elim (fun g => (fun r : NetR P × Core P => ((Sum.inr r.1 : β),
        (⟨({ r.2 with mark := true } : Core P), rfl⟩ : {t : Core P // Marked t}))) <$>
      ProbOracleComp.sample (backStep scfg kn (core1 c' g.1.2.1 g.1.2.2 h f4 g.1.1.2)
        (c'.sc g.1.2.1 g.1.2.2) h f4 σ g.1.1.2)) pure
  let p : ProbOracleComp (HashPorts P V) ((β × {t : Core P // ¬Marked t}) ⊕ γ) :=
    callH (netCall c nq) >>= fun a => ProbOracleComp.sample (drawOpt c'.b) >>= fun b =>
      ProbOracleComp.sample (drawOpt c'.ab) >>= fun ab =>
        if hb : Marked (core1 c' b ab h f4 a.2) then pure (.inr (.inl ⟨(a, b, ab), hb⟩))
        else ProbOracleComp.sample (backStep scfg ⟨bk, false⟩ (core1 c' b ab h f4 a.2)
          (c'.sc b ab) h f4 σ a.2) >>= fun r => split (Sum.inr r.1, r.2)
  have hsplit : ∀ (kn : Knobs) (r : β × Core P), split r >>= Sum.elim (fun x => pure (x.1, x.2.val))
      (fun g => (fun y => (y.1, y.2.val)) <$> bk' kn g) = pure r := by
    intro kn r
    by_cases hy : Marked r.2
    · simp only [split, dite_eq_left hy, pure_bind, Sum.elim_inr, bk', map_pure]
    · simp only [split, dite_eq_right hy, pure_bind, Sum.elim_inl]
  have hbad : ∀ (kn : Knobs) (a : HAns P) (b : P.Row → ZMod 2) (ab : P.OutSeed)
      (hb : Marked (core1 c' b ab h f4 a.2)),
      (fun y => (y.1, y.2.val)) <$> bk' kn (.inl ⟨(a, b, ab), hb⟩) =
        ProbOracleComp.sample (backStep scfg kn (core1 c' b ab h f4 a.2) (c'.sc b ab) h f4 σ a.2)
            >>=
          fun r => pure (Sum.inr r.1, r.2) := by
    intro kn a b ab hb
    simp only [bk', Sum.elim_inl]
    rw [Functor.map_map]
    conv_rhs => rw [← backStep_markAll scfg kn hb _ h f4 σ a.2]
    rw [ProbOracleComp.sample_map, bind_map_left, map_eq_bind_pure_comp]
    rfl
  refine ⟨γ, p, bk' ⟨bk, false⟩, bk' ⟨bk, true⟩, ?_, ?_⟩
  · rw [netAct_dec scfg _ nq c via h f4 σ hr]
    simp only [p, bind_assoc]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _
        (funext fun ab => ?_)))
    by_cases hb : Marked (core1 c' b ab h f4 a.2)
    · rw [dite_eq_left hb, pure_bind, Sum.elim_inr]
      exact (hbad _ a b ab hb).symm
    · rw [dite_eq_right hb, bind_assoc]
      exact congrArg _ (funext fun r => (hsplit _ (Sum.inr r.1, r.2)).symm)
  · rw [netAct_dec scfg _ nq c via h f4 σ hr]
    simp only [p, bind_assoc]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _
        (funext fun ab => ?_)))
    by_cases hb : Marked (core1 c' b ab h f4 a.2)
    · rw [dite_eq_left hb, pure_bind, Sum.elim_inr]
      exact (hbad _ a b ab hb).symm
    · rw [dite_eq_right hb, bind_assoc, backStep_cons_eq scfg bk c' b ab h f4 σ a.2 hb]
      exact congrArg _ (funext fun r => (hsplit _ (Sum.inr r.1, r.2)).symm)

/-- Agreement at a classical network port. -/
theorem agree_netM (bk : BackKind) (nq : NetQ P) (c : Core P) {V : Type} :
    ∃ (γ : Type)
      (p : ProbOracleComp (HashPorts P V)
        ((RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // ¬Marked t}) ⊕ γ))
      (b₁ b₂ : γ → ProbOracleComp (HashPorts P V)
        (RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // Marked t})),
      netAct (V := V) scfg ⟨bk, false⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₁ g)
            ∧
      netAct (V := V) scfg ⟨bk, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₂ g)
            := by
  by_cases hd : ∃ via h f4 σ, route c nq = .dec via h f4 σ
  · obtain ⟨via, h, f4, σ, hr⟩ := hd
    exact agree_decM scfg bk nq c via h f4 σ hr
  · simp only [not_exists] at hd
    obtain ⟨γ, p, b, hX⟩ := agree_of_eq Marked (netAct (V := V) scfg ⟨bk, false⟩ nq c)
    exact ⟨γ, p, b, b, hX, (netAct_eq_of_not_dec scfg _ _ nq c hd).symm.trans hX⟩

/-- **Steps 5 and 8**: with and without the consistency requirement, the activations of the core
handler are identical until `mark`, for every back end, at every port, in cslib's general `agree`
form. -/
theorem step5_agree (bk : BackKind) :
    QMachine.IdenticalUntilBad (coreHandle scfg ⟨bk, false⟩) (coreHandle scfg ⟨bk, true⟩)
      (Marked (P := P)) where
  agree q s _ := by
    rcases q with ⟨i, x⟩ | y | nq
    · obtain ⟨γ, p, b, hX⟩ :=
        agree_of_eq Marked ((coreHandle scfg ⟨bk, false⟩ (.inl (i, x))).run s)
      exact ⟨γ, p, b, b, hX, hX⟩
    · obtain ⟨γ, p, b, hX⟩ :=
        agree_of_eq Marked ((coreHandle scfg ⟨bk, false⟩ (.inr (.inl y))).run s)
      exact ⟨γ, p, b, b, hX, hX⟩
    · cases nq with
      | deliver i => exact agree_netM scfg bk _ s
      | read i => exact agree_netM scfg bk _ s
      | inject i m => exact agree_netM scfg bk _ s
      | ro q =>
        cases q with
        | mainQuery =>
          obtain ⟨γ, p, b, hX⟩ :=
            agree_of_eq Marked ((coreHandle scfg ⟨bk, false⟩ (.inr (.inr (.ro .mainQuery)))).run s)
          exact ⟨γ, p, b, b, hX, hX⟩
        | bindQuery =>
          obtain ⟨γ, p, b, hX⟩ :=
            agree_of_eq Marked ((coreHandle scfg ⟨bk, false⟩ (.inr (.inr (.ro .bindQuery)))).run s)
          exact ⟨γ, p, b, b, hX, hX⟩
  absorb_first q s hs := absorbMark scfg _ q s hs
  absorb_second q s hs := absorbMark scfg _ q s hs

end Agree

/-! ### The lift through `comp`, in the event form -/

section Lift

instance instDecidablePredMarked : DecidablePred (Marked (P := P)) := fun c =>
  inferInstanceAs (Decidable (c.mark = true))

theorem decide_marked (c : Core P) : decide (Marked c) = c.mark := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases mark <;> rfl

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

theorem SFix_eq_mk (kn : Knobs) (cfg : HybCfg) :
    SFix P keyS scfg kn cfg = QMachine.mk (Core P) (initCore P keyS cfg) (coreHandle scfg kn) := rfl

variable {OH : Type} [Wires OH]
  (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Steps 5 and 8 through `comp`**, for every closed packet-hash machine `H`: the configurations
`cfg₁` (without, first) and `cfg₂` (with the consistency requirement), with the same initial law,
give every program `Y` probabilities of every event within the probability that the first
machine's final core is marked. -/
theorem abs_run_comp_le_mark (bk : BackKind) (cfg₁ cfg₂ : HybCfg)
    (hinit : (initCore P keyS cfg₁).eval = (initCore P keyS cfg₂).eval)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SFix P keyS scfg ⟨bk, false⟩ cfg₁).comp H).run Y ρ).toOuterMeasure S).toReal -
      ((((SFix P keyS scfg ⟨bk, true⟩ cfg₂).comp H).run Y ρ).toOuterMeasure S).toReal| ≤
      (Game.succProbability ((((SFix P keyS scfg ⟨bk, false⟩ cfg₁).comp H).runState Y ρ).map
        fun x => x.2.1.mark) : ℝ) := by
  rw [toReal_toOuterMeasure_eq, toReal_toOuterMeasure_eq, ← run_map_eq, ← run_map_eq,
    ← Game.coe_advantage, NNReal.coe_le_coe]
  have h := QMachine.advantage_run_comp_le_of_identicalUntilBad (σ := Core P)
    (init₁ := initCore P keyS cfg₁) (init₂ := initCore P keyS cfg₂)
    (h₁ := coreHandle scfg ⟨bk, false⟩) (h₂ := coreHandle scfg ⟨bk, true⟩) (bad := Marked)
    (step5_agree scfg bk) hinit H (eventBool S <$> Y) ρ
  refine h.trans (le_of_eq ?_)
  rw [Receiver.Rows.runState_map, PMF.map_comp]
  show Game.succProbability
      (PMF.map _ (((SFix P keyS scfg ⟨bk, false⟩ cfg₁).comp H).runState Y ρ)) = _
  congr 2

/-! ### Steps 5 and 8 in the shape of `SenderCase` -/

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)


/-- **Step 5** (`h3` → `h5`, both full): the environment's composites differ on every event by at
most the probability that hybrid 4's full composite ends marked, on the program
`Y = ((A κ {0}).liftRight … ).host WZ).link Z`. -/
theorem step5_le_mark
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h3).comp (hashOf (extractableHash P)))).run Z
          ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h5).comp (hashOf (extractableHash P)))).run Z
          ρ).toOuterMeasure S).toReal| ≤
      (Game.succProbability ((((SFix P keyS scfg HybCfg.h3.knobs HybCfg.h3).comp
        (hashOf (extractableHash P))).runState
          ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
            WZ).link Z) (zeroExtend ρ (Wires.card (A.Reg κ)))).map fun x => x.2.1.mark) : ℝ) := by
  rw [QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h3).comp (hashOf (extractableHash P))),
    QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h5).comp (hashOf (extractableHash P))),
    SOuter_comp_run keyS scfg (hashOf (extractableHash P)),
    SOuter_comp_run keyS scfg (hashOf (extractableHash P))]
  exact abs_run_comp_le_mark keyS scfg (hashOf (extractableHash P)) .honest HybCfg.h3 HybCfg.h5 rfl
    _ _ S


/-- **Step 8** (`h7` → `h8`, both full): the environment's composites differ on every event by at
most the probability that hybrid 8's full composite ends marked (hybrid 8 is the first machine). -/
theorem step8_le_mark
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h7).comp (hashOf (extractableHash P)))).run Z
          ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h8).comp (hashOf (extractableHash P)))).run Z
          ρ).toOuterMeasure S).toReal| ≤
      (Game.succProbability ((((SFix P keyS scfg HybCfg.h8.knobs HybCfg.h8).comp
        (hashOf (extractableHash P))).runState
          ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
            WZ).link Z) (zeroExtend ρ (Wires.card (A.Reg κ)))).map fun x => x.2.1.mark) : ℝ) := by
  rw [abs_sub_comm,
    QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h8).comp (hashOf (extractableHash P))),
    QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h7).comp (hashOf (extractableHash P))),
    SOuter_comp_run keyS scfg (hashOf (extractableHash P)),
    SOuter_comp_run keyS scfg (hashOf (extractableHash P))]
  exact abs_run_comp_le_mark keyS scfg (hashOf (extractableHash P)) .sim HybCfg.h8 HybCfg.h7 rfl
    _ _ S

end Lift

end QromOT.BatchOTq.Sender.Mark
