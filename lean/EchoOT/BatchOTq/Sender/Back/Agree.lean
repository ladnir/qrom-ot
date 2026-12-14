import EchoOT.BatchOTq.Sender.Back.Ports
import EchoOT.BatchOT.Sender.Proofs.BadWeightProbs

/-!
# Step 6: the honest and the mixed back end are identical until a flag is up

`step6_agree`: `QMachine.IdenticalUntilBad (coreHandle scfg ⟨honest, true⟩)
(coreHandle scfg ⟨mixed, true⟩) Bad6`, with `Bad6 c := c.flag₁ ∨ c.flag₂`, in the general `agree`
form.

* **Absorption.** The flags are sticky: every activation ORs them (`raise`), as a program
  identity (`coreHandle_raise`).
* **Agreement.** The two handlers differ only in `backStep`. Off the decision the programs are
  equal. At the decision the common prefix is the read and the draws of `b`, `ab`; if `core1` has a
  flag up, the two back ends go to the bad branch (their outcomes keep the flags); otherwise, where
  `badAt` holds, `step6Mark_cases` and `simAccept_eq` show that both reject alike
  (`backStep_mixed_eq`).
-/

namespace EchoOT.BatchOTq.Sender.Back

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
open EchoOT.BatchOT.CorruptSender.Proofs
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The bad event and the raise of the flags -/

/-- **The bad event of step 6**: a flag is up. -/
def Bad6 (c : Core P) : Prop := c.flag₁ = true ∨ c.flag₂ = true

/-- The flags ORed with `f₁`, `f₂`. -/
def raise (f₁ f₂ : Bool) (t : Core P) : Core P :=
  { t with flag₁ := t.flag₁ || f₁, flag₂ := t.flag₂ || f₂ }

/-- The flags of `t` include `f₁`, `f₂`. -/
def Keeps (f₁ f₂ : Bool) (t : Core P) : Prop :=
  (t.flag₁ || f₁) = t.flag₁ ∧ (t.flag₂ || f₂) = t.flag₂

theorem raise_eq {f₁ f₂ : Bool} {t : Core P} (h : Keeps f₁ f₂ t) : raise f₁ f₂ t = t := by
  unfold raise
  rw [h.1, h.2]

theorem raiseR_eq {α : Type} {f₁ f₂ : Bool} (a : α) (t : Core P) (h : Keeps f₁ f₂ t) :
    (a, raise f₁ f₂ t) = (a, t) := by
  rw [raise_eq h]

theorem keeps_self (c : Core P) : Keeps c.flag₁ c.flag₂ c := ⟨Bool.or_self _, Bool.or_self _⟩

theorem or_keep {a f : Bool} (h : (a || f) = a) (d : Bool) : ((a || d) || f) = (a || d) := by
  cases a <;> cases d <;> cases f <;> simp_all

theorem bad6_raise {f₁ f₂ : Bool} (t : Core P) (h : f₁ = true ∨ f₂ = true) :
    Bad6 (raise f₁ f₂ t) := by
  rcases h with h | h
  · left
    simp [raise, h]
  · right
    simp [raise, h]

section Keeps

variable {f₁ f₂ : Bool}

theorem keeps_upd (via : Option (Flight P)) {c : Core P} (h : Keeps f₁ f₂ c) :
    Keeps f₁ f₂ (upd via c) := by
  cases via
  · exact h
  · exact h

theorem keeps_core1 {c : Core P} (hk : Keeps f₁ f₂ c) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) : Keeps f₁ f₂ (core1 c b ab h f4 y) :=
  ⟨or_keep hk.1 _, or_keep hk.2 _⟩

theorem keeps_inputCore (x : BatchInput P) {c : Core P} (hk : Keeps f₁ f₂ c) :
    Keeps f₁ f₂ (inputCore x c).2 := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases x <;> (rcases σ' with _ | σ) <;> exact hk

theorem keeps_flight6Core {c : Core P} (hk : Keeps f₁ f₂ c) (lab : P.Row → P.L) (σ : P.Choice)
    (f6 : P.Flight6) : Keeps f₁ f₂ (flight6Core c lab σ f6).2 := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold flight6Core
  rcases fin with _ | fin
  · rcases b with _ | b <;> rcases ab with _ | ab
    · exact hk
    · exact hk
    · exact hk
    · dsimp only
      rcases Receiver.output T (Core.sc _ b ab).recv σ (some lab) (some f6) with _ | o <;> exact hk
  · exact hk

theorem keeps_honestDecide {c₁ : Core P} (hk : Keeps f₁ f₂ c₁) (rc : RecvCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    Keeps f₁ f₂ (honestDecide c₁ rc cons h f4 σ y).2 := by
  unfold honestDecide
  rcases honestState c₁.T rc cons c₁.eS (some h) (some f4) y with _ | lab
  · exact hk
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5
    · exact hk
    · exact hk

end Keeps

/-! ### The flags are sticky, as program identities -/

section Sticky

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) {f₁ f₂ : Bool}

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_raise {c₁ : Core P} (hk : Keeps f₁ f₂ c₁) (s : SimCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> simDecide scfg c₁ s cons h f4 y =
      simDecide scfg c₁ s cons h f4 y := by
  unfold simDecide
  split_ifs
  · simp only [map_bind, map_pure]
    refine congrArg _ (funext fun u => ?_)
    exact congrArg pure (raiseR_eq _ _ hk)
  · rw [map_pure]
    exact congrArg pure (raiseR_eq _ _ hk)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem backStep_raise (kn : Knobs) {c₁ : Core P} (hk : Keeps f₁ f₂ c₁) (s : SimCoins P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> backStep scfg kn c₁ s h f4 σ y =
      backStep scfg kn c₁ s h f4 σ y := by
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [backStep, map_pure]
    exact congrArg pure (raiseR_eq _ _ (keeps_honestDecide hk _ _ _ _ _ _))
  · simp only [backStep]
    split_ifs
    · exact simDecide_raise scfg hk _ _ _ _ _
    · rw [map_pure]
      exact congrArg pure (raiseR_eq _ _ (keeps_honestDecide hk _ _ _ _ _ _))
  · exact simDecide_raise scfg hk _ _ _ _ _

omit [Nonempty P.Table] in
theorem decision_raise (kn : Knobs) {c : Core P} (hk : Keeps f₁ f₂ c) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> decision scfg kn c h f4 σ y =
      decision scfg kn c h f4 σ y := by
  rw [decision_eq, map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [map_bind]
  refine congrArg _ (funext fun ab => ?_)
  exact backStep_raise scfg kn (keeps_core1 hk b ab h f4 y) _ h f4 σ y

omit [Nonempty P.OutSeed] in
theorem front3_raise {c : Core P} (hk : Keeps f₁ f₂ c) (h : P.Flight2) (e : Option P.Packet) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> front3 c h e = front3 c h e := by
  unfold front3
  simp only [map_bind, map_pure]
  refine congrArg _ (funext fun v => ?_)
  exact congrArg pure (raiseR_eq _ _ ⟨or_keep hk.1 _, hk.2⟩)

theorem leaf_raise (kn : Knobs) (r : Route P) {c : Core P} (hk : Keeps f₁ f₂ c) (a : HAns P) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> leaf scfg kn r c a = leaf scfg kn r c a := by
  cases r with
  | stall via =>
    simp only [leaf, map_pure]
    exact congrArg pure (raiseR_eq _ _ (keeps_upd via hk))
  | ret r =>
    simp only [leaf, map_pure]
    exact congrArg pure (raiseR_eq _ _ hk)
  | f1 =>
    simp only [leaf, map_pure]
    exact congrArg pure (raiseR_eq _ _ hk)
  | f3 via h => exact front3_raise (keeps_upd via hk) h a.1
  | dec via h f4 σ => exact decision_raise scfg kn (keeps_upd via hk) h f4 σ a.2
  | f6 via lab σ f6 =>
    simp only [leaf, map_pure]
    exact congrArg pure (raiseR_eq _ _ (keeps_flight6Core (keeps_upd via hk) lab σ f6))

theorem netStepC_raise (kn : Knobs) {c : Core P} (hk : Keeps f₁ f₂ c) (nq : NetQ P) (a : HAns P) :
    (fun r => (r.1, raise f₁ f₂ r.2)) <$> netStepC scfg kn c nq a = netStepC scfg kn c nq a := by
  rw [netStepC_eq_leaf]
  exact leaf_raise scfg kn _ hk a

theorem netAct_raise (kn : Knobs) {c : Core P} (hk : Keeps f₁ f₂ c) (nq : NetQ P) {V : Type} :
    (fun y => (y.1, raise f₁ f₂ y.2)) <$> netAct (V := V) scfg kn nq c = netAct scfg kn nq c := by
  rw [netAct_eq, map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [map_bind]
  simp only [map_pure]
  conv_rhs => rw [← netStepC_raise scfg kn hk nq a]
  rw [ProbOracleComp.sample_map, bind_map_left]

/-- **The flags are sticky**: every activation of `coreHandle` keeps the flags of its core, as a
program identity. -/
theorem coreHandle_raise (kn : Knobs) {c : Core P} (hk : Keeps f₁ f₂ c) (q : RIdx P) :
    (fun y => (y.1, raise f₁ f₂ y.2)) <$> (coreHandle scfg kn q).run c =
      (coreHandle scfg kn q).run c := by
  rcases q with ⟨i, x⟩ | y | nq
  · rw [coreHandle_party, map_pure]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact congrArg pure (raiseR_eq _ _ hk)
    · simp only [hi, ite_false]
      exact congrArg pure (raiseR_eq _ _ (keeps_inputCore x hk))
  · rw [coreHandle_adv, map_pure]
    exact congrArg pure (raiseR_eq _ _ hk)
  · cases nq with
    | deliver i => exact netAct_raise scfg kn hk _
    | read i => exact netAct_raise scfg kn hk _
    | inject i m => exact netAct_raise scfg kn hk _
    | ro q =>
      cases q with
      | mainQuery =>
        rw [coreHandle_main, map_bind]
        simp only [map_pure]
        exact congrArg _ (funext fun _ => congrArg pure (raiseR_eq _ _ hk))
      | bindQuery =>
        rw [coreHandle_bind, map_bind]
        simp only [map_pure]
        exact congrArg _ (funext fun _ => congrArg pure (raiseR_eq _ _ hk))

/-- **Absorption**: from a bad core, every outcome is bad (as a program). -/
theorem absorb6 (kn : Knobs) (q : RIdx P) (c : Core P) (hc : Bad6 c) :
    ∃ b : ProbOracleComp (HashPorts P (Empty ⊕ RLend P q)) (RSpec P q × {t : Core P // Bad6 t}),
      (coreHandle scfg kn q).run c = (fun y => (y.1, y.2.val)) <$> b :=
  ⟨(fun y => (y.1, ⟨raise c.flag₁ c.flag₂ y.2, bad6_raise _ hc⟩)) <$> (coreHandle scfg kn q).run c,
    by
      rw [Functor.map_map]
      exact (coreHandle_raise scfg kn (keeps_self c) q).symm⟩

end Sticky

/-! ### Agreement -/

/-- Equal activations agree until bad (the split of the outcome by `bad`). -/
theorem agree_of_eq {ι : Type} {spec : ι → Type} {β σ : Type} (bad : σ → Prop)
    (X : ProbOracleComp spec (β × σ)) :
    ∃ (γ : Type) (p : ProbOracleComp spec ((β × {t // ¬bad t}) ⊕ γ))
      (b : γ → ProbOracleComp spec (β × {t // bad t})),
      X = p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b g)
          := by
  classical
  refine ⟨β × {t // bad t}, X >>= fun r =>
    if hr : bad r.2 then pure (.inr (r.1, ⟨r.2, hr⟩)) else pure (.inl (r.1, ⟨r.2, hr⟩)), pure, ?_⟩
  conv_lhs => rw [← bind_pure X]
  rw [bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  by_cases hr : bad r.2
  · rw [dite_eq_left hr, pure_bind]
    simp only [Sum.elim_inr, map_pure]
  · rw [dite_eq_right hr, pure_bind]
    rfl

section Agree

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

/-- Off the decision, the activation does not read the back end. -/
theorem netAct_eq_of_not_dec (kn₁ kn₂ : Knobs) (nq : NetQ P) (c : Core P)
    (hr : ∀ via h f4 σ, route c nq ≠ .dec via h f4 σ) {V : Type} :
    netAct (V := V) scfg kn₁ nq c = netAct scfg kn₂ nq c := by
  rw [netAct_eq, netAct_eq]
  refine congrArg _ (funext fun a => ?_)
  rw [netStepC_eq_leaf, netStepC_eq_leaf]
  rcases hroute : route c nq with via | r | _ | ⟨via, h⟩ | ⟨via, h, f4, σ⟩ | ⟨via, lab, σ, f6⟩
  all_goals first | rfl | exact absurd hroute (hr _ _ _ _)

/-- The decision activation, written out: the read, the draws of `b` and `ab`, the back end. -/
theorem netAct_dec (kn : Knobs) (nq : NetQ P) (c : Core P) (via : Option (Flight P))
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (hr : route c nq = .dec via h f4 σ)
    {V : Type} :
    netAct (V := V) scfg kn nq c = callH (netCall c nq) >>= fun a =>
      ProbOracleComp.sample (drawOpt (upd via c).b) >>= fun b =>
        ProbOracleComp.sample (drawOpt (upd via c).ab) >>= fun ab =>
          ProbOracleComp.sample (backStep scfg kn (core1 (upd via c) b ab h f4 a.2)
            ((upd via c).sc b ab) h f4 σ a.2) >>= fun r => pure (Sum.inr r.1, r.2) := by
  rw [netAct_eq]
  refine congrArg _ (funext fun a => ?_)
  rw [netStepC_eq_leaf, hr]
  show ProbOracleComp.sample (decision scfg kn (upd via c) h f4 σ a.2) >>= _ = _
  rw [decision_eq, ProbOracleComp.sample_bind, bind_assoc]
  refine congrArg _ (funext fun b => ?_)
  rw [ProbOracleComp.sample_bind, bind_assoc]

open Classical in
omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- **At a good `core1`, the mixed back end is the honest one**: where `badAt` holds, no flag
means no `step6Mark` (`step6Mark_cases`), so the honest receiver rejects, and so does the
simulator (`simAccept_eq`). -/
theorem backStep_mixed_eq (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) (hgood : ¬Bad6 (core1 c b ab h f4 y)) :
    backStep scfg ⟨.mixed, true⟩ (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y =
      backStep scfg ⟨.honest, true⟩ (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y := by
  have hg := hgood
  simp only [Bad6, core1, Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
  obtain ⟨⟨-, hzs⟩, -, hrk⟩ := hg
  simp only [backStep]
  split_ifs with hb
  · have hns : honestState (core1 c b ab h f4 y).T (c.sc b ab).recv true
        (core1 c b ab h f4 y).eS (some h) (some f4) y = none := by
      by_contra hne
      have hm : step6Mark P (core1 c b ab h f4 y).T (c.sc b ab) (core1 c b ab h f4 y).eS (some h)
          (some f4) y := ⟨Option.isSome_iff_ne_none.mpr hne, hb⟩
      rcases step6Mark_cases _ _ _ _ _ _ hm with h1 | h1 | h1
      · exact hzs.1 h1
      · exact hzs.2 h1
      · exact hrk h1
    unfold simDecide honestDecide
    rw [simAccept_eq, hns]
    rfl
  · rfl

open Classical in
/-- **Agreement at the decision**, from a good core. -/
theorem agree_dec (nq : NetQ P) (c : Core P) (via : Option (Flight P)) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (hr : route c nq = .dec via h f4 σ) {V : Type} :
    ∃ (γ : Type)
      (p : ProbOracleComp (HashPorts P V)
        ((RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // ¬Bad6 t}) ⊕ γ))
      (b₁ b₂ : γ → ProbOracleComp (HashPorts P V)
        (RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // Bad6 t})),
      netAct (V := V) scfg ⟨.honest, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₁ g)
            ∧
      netAct (V := V) scfg ⟨.mixed, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₂ g)
            := by
  set c' := upd via c
  let β : Type := RoutedNetR (OTOutput P.Output) (NetR P)
  let G : Type := {x : HAns P × (P.Row → ZMod 2) × P.OutSeed // Bad6
      (core1 c' x.2.1 x.2.2 h f4 x.1.2)}
  let γ : Type := G ⊕ (β × {t : Core P // Bad6 t})
  let split : β × Core P → ProbOracleComp (HashPorts P V) ((β × {t : Core P // ¬Bad6 t}) ⊕ γ) :=
    fun r => if hy : Bad6 r.2 then pure (.inr (.inr (r.1, ⟨r.2, hy⟩)))
      else pure (.inl (r.1, ⟨r.2, hy⟩))
  let bk : Knobs → γ → ProbOracleComp (HashPorts P V) (β × {t : Core P // Bad6 t}) := fun kn =>
    Sum.elim (fun g => (fun r => ((Sum.inr r.1 : β),
        (⟨raise (core1 c' g.1.2.1 g.1.2.2 h f4 g.1.1.2).flag₁
        (core1 c' g.1.2.1 g.1.2.2 h f4 g.1.1.2).flag₂ r.2, bad6_raise _ g.2⟩ :
            {t : Core P // Bad6 t}))) <$>
      ProbOracleComp.sample (backStep scfg kn (core1 c' g.1.2.1 g.1.2.2 h f4 g.1.1.2)
        (c'.sc g.1.2.1 g.1.2.2) h f4 σ g.1.1.2)) pure
  let p : ProbOracleComp (HashPorts P V) ((β × {t : Core P // ¬Bad6 t}) ⊕ γ) :=
    callH (netCall c nq) >>= fun a => ProbOracleComp.sample (drawOpt c'.b) >>= fun b =>
      ProbOracleComp.sample (drawOpt c'.ab) >>= fun ab =>
        if hb : Bad6 (core1 c' b ab h f4 a.2) then pure (.inr (.inl ⟨(a, b, ab), hb⟩))
        else ProbOracleComp.sample (backStep scfg ⟨.honest, true⟩ (core1 c' b ab h f4 a.2)
          (c'.sc b ab) h f4 σ a.2) >>= fun r => split (Sum.inr r.1, r.2)
  have hsplit : ∀ r : β × Core P, split r >>= Sum.elim (fun x => pure (x.1, x.2.val))
      (fun g => (fun y => (y.1, y.2.val)) <$> bk ⟨.honest, true⟩ g) = pure r ∧
      split r >>= Sum.elim (fun x => pure (x.1, x.2.val))
        (fun g => (fun y => (y.1, y.2.val)) <$> bk ⟨.mixed, true⟩ g) = pure r := by
    intro r
    by_cases hy : Bad6 r.2
    · simp only [split, dite_eq_left hy, pure_bind, Sum.elim_inr, bk, map_pure]
      refine ⟨?_, ?_⟩ <;> trivial
    · simp only [split, dite_eq_right hy, pure_bind, Sum.elim_inl]
      refine ⟨?_, ?_⟩ <;> trivial
  have hbad : ∀ (kn : Knobs) (a : HAns P) (b : P.Row → ZMod 2) (ab : P.OutSeed)
      (hb : Bad6 (core1 c' b ab h f4 a.2)),
      (fun y => (y.1, y.2.val)) <$> bk kn (.inl ⟨(a, b, ab), hb⟩) =
        ProbOracleComp.sample (backStep scfg kn (core1 c' b ab h f4 a.2) (c'.sc b ab) h f4 σ a.2)
            >>=
          fun r => pure (Sum.inr r.1, r.2) := by
    intro kn a b ab hb
    simp only [bk, Sum.elim_inl]
    rw [Functor.map_map]
    conv_rhs => rw [← backStep_raise scfg kn (keeps_self (core1 c' b ab h f4 a.2)) _ h f4 σ a.2]
    rw [ProbOracleComp.sample_map, bind_map_left, map_eq_bind_pure_comp]
    rfl
  refine ⟨γ, p, bk ⟨.honest, true⟩, bk ⟨.mixed, true⟩, ?_, ?_⟩
  · rw [netAct_dec scfg _ nq c via h f4 σ hr]
    simp only [p, bind_assoc]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _
        (funext fun ab => ?_)))
    by_cases hb : Bad6 (core1 c' b ab h f4 a.2)
    · rw [dite_eq_left hb, pure_bind, Sum.elim_inr]
      exact (hbad _ a b ab hb).symm
    · rw [dite_eq_right hb, bind_assoc]
      exact congrArg _ (funext fun r => ((hsplit (Sum.inr r.1, r.2)).1).symm)
  · rw [netAct_dec scfg _ nq c via h f4 σ hr]
    simp only [p, bind_assoc]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _
        (funext fun ab => ?_)))
    by_cases hb : Bad6 (core1 c' b ab h f4 a.2)
    · rw [dite_eq_left hb, pure_bind, Sum.elim_inr]
      exact (hbad _ a b ab hb).symm
    · rw [dite_eq_right hb, bind_assoc, backStep_mixed_eq scfg c' b ab h f4 σ a.2 hb]
      exact congrArg _ (funext fun r => ((hsplit (Sum.inr r.1, r.2)).2).symm)

/-- Agreement at a classical network port, from a good core. -/
theorem agree_net (nq : NetQ P) (c : Core P) {V : Type} :
    ∃ (γ : Type)
      (p : ProbOracleComp (HashPorts P V)
        ((RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // ¬Bad6 t}) ⊕ γ))
      (b₁ b₂ : γ → ProbOracleComp (HashPorts P V)
        (RoutedNetR (OTOutput P.Output) (NetR P) × {t : Core P // Bad6 t})),
      netAct (V := V) scfg ⟨.honest, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₁ g)
            ∧
      netAct (V := V) scfg ⟨.mixed, true⟩ nq c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val)) (fun g => (fun y => (y.1, y.2.val)) <$> b₂ g)
            := by
  by_cases hd : ∃ via h f4 σ, route c nq = .dec via h f4 σ
  · obtain ⟨via, h, f4, σ, hr⟩ := hd
    exact agree_dec scfg nq c via h f4 σ hr
  · push Not at hd
    obtain ⟨γ, p, b, hX⟩ := agree_of_eq Bad6 (netAct (V := V) scfg ⟨.honest, true⟩ nq c)
    exact ⟨γ, p, b, b, hX, (netAct_eq_of_not_dec scfg _ _ nq c hd).symm.trans hX⟩

/-- **Step 6**: the honest and the mixed back end (with the consistency requirement) are identical
until a flag is up, in cslib's general `agree` form. -/
theorem step6_agree :
    QMachine.IdenticalUntilBad (coreHandle scfg ⟨.honest, true⟩) (coreHandle scfg ⟨.mixed, true⟩)
      (Bad6 (P := P)) where
  agree q s _ := by
    rcases q with ⟨i, x⟩ | y | nq
    · obtain ⟨γ, p, b, hX⟩ := agree_of_eq Bad6 ((coreHandle scfg ⟨.honest, true⟩ (.inl (i, x))).run
        s)
      exact ⟨γ, p, b, b, hX, hX⟩
    · obtain ⟨γ, p, b, hX⟩ := agree_of_eq Bad6 ((coreHandle scfg ⟨.honest, true⟩
        (.inr (.inl y))).run s)
      exact ⟨γ, p, b, b, hX, hX⟩
    · cases nq with
      | deliver i => exact agree_net scfg _ s
      | read i => exact agree_net scfg _ s
      | inject i m => exact agree_net scfg _ s
      | ro q =>
        cases q with
        | mainQuery =>
          obtain ⟨γ, p, b, hX⟩ :=
            agree_of_eq Bad6 ((coreHandle scfg ⟨.honest, true⟩ (.inr (.inr (.ro .mainQuery)))).run
                s)
          exact ⟨γ, p, b, b, hX, hX⟩
        | bindQuery =>
          obtain ⟨γ, p, b, hX⟩ :=
            agree_of_eq Bad6 ((coreHandle scfg ⟨.honest, true⟩ (.inr (.inr (.ro .bindQuery)))).run
                s)
          exact ⟨γ, p, b, b, hX, hX⟩
  absorb_first q s hs := absorb6 scfg _ q s hs
  absorb_second q s hs := absorb6 scfg _ q s hs

end Agree

end EchoOT.BatchOTq.Sender.Back
