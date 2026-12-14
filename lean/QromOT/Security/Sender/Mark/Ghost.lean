import QromOT.Security.Sender.Bridge.Erase
import QromOT.Security.Sender.Back.Ports
import QromOT.Security.Sender.Statement

/-!
# Steps 4b and 8b: the extracted packet reaches only ghosts

Hybrids 4 (`h3`) and 8 (`h8`) exist over stream 1's extractable oracle in two versions: the
**full** one, `(SOuter cfg).comp (hashOf (extractableHash P))`, where the receiver gets the
extracted packet `ê` at the flight-3 activation, and the **blind** one,
`(SOuter cfg).comp (hashOfBlind (forget (extractableHash P)))`, where it gets `none`. With
`consistent = false` the receiver's behaviour does not read `e_S`: it is written only into
`cut.2`, and read only into `mark` and `flag₁` (`honestState`/`simAccept` ignore it). So the two
versions have the same law (stream 1's `run_erase`), with `g = erase`, the core with `cut.2`,
`mark` and `flag₁` erased.

## The hypothesis of `run_erase`

`run_erase` asks, for every two states with the same `g`, that the two activations make the same
calls up to `extract`'s reply (`UpToExtract`), with the same replies and `g`-equal end states. Its
quantifier ranges over **all** states of the machine. For `SOuter cfg` the state carries the knobs,
so states with `consistent = true` are included, and there the decision does read `e_S`: the
hypothesis is false for `SOuter`. It holds for the fixed-knob device `SFix kn cfg` with
`kn.consistent = false` (`ghost_hM`), and `SOuter_comp_run` passes from `SOuter cfg` to
`SFix cfg.knobs cfg` on both sides (`SOuter_erase`).

## Proof of `ghost_hM`

Two cores with the same `erase` are `c` and `gset c x m fl` with `cutE x = cutE c.cut`
(`eq_gset_of_erase`). An activation is a hash call (`callH (netCall c q)`, the same call on both
sides), then a private sample of `netStepC` on the answer, which is the leaf of the route
(`netStepC_eq_leaf`); the route reads no ghost. The answers of the two sides may differ only in
the extracted packet (`a.2 = a'.2`). Each leaf is a program over `ProbComp` that makes the same
draws on both sides (`Lockstep`), with the same reply and `erase`-equal cores at the end
(`leaf_lockstep`); at the decision this uses `honestState`/`simAccept` with `consistent = false`
(`honestState_false`, `simAccept_false`). A `Lockstep` pair of samples is an `UpToExtract` pair
(`upto_sample_bind`).

## Main results

* `ghost_hM`: the hypothesis of `run_erase` for `SFix kn cfg`, `kn.consistent = false`.
* `SFix_erase`, `SOuter_erase`: full = blind, for every closed program, `consistent = false`.
* `step4b`, `step8b`: the same at `h3` and `h8`, in `SenderCase`'s environment form.
-/

namespace QromOT.BatchOTq.Sender.Mark

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.Back
  QromOT.BatchOTq.Sender.Bridge QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {P : Params}

/-! ### The ghost-free part of a core -/

/-- The cut record with the extracted packet erased. -/
def cutE (x : Option (P.Flight2 × Option P.Packet)) : Option (P.Flight2 × Option P.Packet) :=
  x.map fun y => (y.1, none)

/-- **The ghost-free part of a core**: the extracted packet `e_S` of the cut record, `mark` and
`flag₁` erased; the knobs-free core keeps every other field. -/
def erase (c : Core P) : Core P :=
  { c with cut := cutE c.cut, mark := false, flag₁ := false }

/-- The core `c` with the ghost fields `cut := x`, `mark := m`, `flag₁ := fl`. -/
def gset (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool) : Core P :=
  { c with cut := x, mark := m, flag₁ := fl }

section GSet

variable (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)

@[simp] theorem gset_T : (gset c x m fl).T = c.T := rfl
@[simp] theorem gset_b : (gset c x m fl).b = c.b := rfl
@[simp] theorem gset_ab : (gset c x m fl).ab = c.ab := rfl
@[simp] theorem gset_fin : (gset c x m fl).fin = c.fin := rfl
@[simp] theorem gset_sc (b : P.Row → ZMod 2) (ab : P.OutSeed) : (gset c x m fl).sc b ab = c.sc b ab
    :=
  rfl

end GSet

/-- Changing the ghosts, with the same digest in the cut record, keeps `erase`. -/
theorem erase_gset (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (hx : cutE x = cutE c.cut) : erase (gset c x m fl) = erase c := by
  change ({ c with cut := cutE x, mark := false, flag₁ := false } : Core P) =
    { c with cut := cutE c.cut, mark := false, flag₁ := false }
  rw [hx]

/-- **Two cores with the same `erase`** differ only in the ghosts. -/
theorem eq_gset_of_erase {c c' : Core P} (h : erase c = erase c') :
    ∃ x m fl, c' = gset c x m fl ∧ cutE x = cutE c.cut := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  obtain ⟨T', pr', vS', n', b', k', K', ρ', ab', σ', ph', out', sOut', cut', dec', mark', fl₁',
      fl₂',
    fin'⟩ := c'
  have hT : T = T' := congrArg Core.T h
  have hpr : pr = pr' := congrArg Core.prog h
  have hvS : vS = vS' := congrArg Core.vS h
  have hn : n = n' := congrArg Core.n h
  have hb : b = b' := congrArg Core.b h
  have hk : k = k' := congrArg Core.k h
  have hK : K = K' := congrArg Core.K h
  have hρ : ρ = ρ' := congrArg Core.ρ h
  have hab : ab = ab' := congrArg Core.ab h
  have hσ : σ = σ' := congrArg Core.σ h
  have hph : ph = ph' := congrArg Core.phase h
  have hout : out = out' := congrArg Core.out h
  have hsOut : sOut = sOut' := congrArg Core.sOut h
  have hdec : dec = dec' := congrArg Core.dec h
  have hfl₂ : fl₂ = fl₂' := congrArg Core.flag₂ h
  have hfin : fin = fin' := congrArg Core.fin h
  have hcut : cutE cut = cutE cut' := congrArg Core.cut h
  subst hT hpr hvS hn hb hk hK hρ hab hσ hph hout hsOut hdec hfl₂ hfin
  exact ⟨cut', mark', fl₁', rfl, hcut.symm⟩

/-- The relation of two outcomes: the same reply, the same ghost-free core. -/
abbrev GRel {β : Type} (x y : β × Core P) : Prop := x.1 = y.1 ∧ erase x.2 = erase y.2

theorem rel_gset {β : Type} (r : β) (c : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) (hx : cutE x = cutE c.cut) : GRel (r, c) (r, gset c x m fl) :=
  ⟨rfl, (erase_gset c x m fl hx).symm⟩

theorem upd_gset (via : Option (Flight P)) (c : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) : upd via (gset c x m fl) = gset (upd via c) x m fl := by
  cases via <;> rfl

theorem upd_cut (via : Option (Flight P)) (c : Core P) : (upd via c).cut = c.cut := by
  cases via <;> rfl

theorem route_gset (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (q : NetQ P) : route (gset c x m fl) q = route c q := rfl

theorem netCall_gset (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (q : NetQ P) : netCall (gset c x m fl) q = netCall c q := rfl

/-! ### With `consistent = false` the checks do not read `e_S` -/

/-- The honest checks without the consistency requirement do not read the extracted packet. -/
theorem honestState_false (T : P.Table) (rc : RecvCoins P) (e e' : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb) :
    honestState T rc false e m2 m4 y = honestState T rc false e' m2 m4 y := by
  cases m2 <;> cases m4 <;> simp [honestState]

/-- The simulator's acceptance without the consistency requirement does not read the extracted
packet. -/
theorem simAccept_false (T : P.Table) (s : SimCoins P) (e e' : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb) :
    simAccept T s false e m2 m4 y = simAccept T s false e' m2 m4 y := by
  cases m2 <;> cases m4 <;> simp [simAccept]

theorem honestDecide_gset (c₁ : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (rc : RecvCoins P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    honestDecide (gset c₁ x m fl) rc false h f4 σ y =
      ((honestDecide c₁ rc false h f4 σ y).1, gset (honestDecide c₁ rc false h f4 σ y).2 x m fl) :=
          by
  have hs : honestState (gset c₁ x m fl).T rc false (gset c₁ x m fl).eS (some h) (some f4) y =
      honestState c₁.T rc false c₁.eS (some h) (some f4) y :=
    honestState_false _ _ _ _ _ _ _
  unfold honestDecide
  rw [hs]
  rcases honestState c₁.T rc false c₁.eS (some h) (some f4) y with _ | lab
  · rfl
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5 <;> rfl

theorem honestDecide_cut (c₁ : Core P) (rc : RecvCoins P) (cons : Bool) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    (honestDecide c₁ rc cons h f4 σ y).2.cut = c₁.cut := by
  unfold honestDecide
  rcases honestState c₁.T rc cons c₁.eS (some h) (some f4) y with _ | lab
  · rfl
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5 <;> rfl

theorem honestDecide_rel (c₁ : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (hx : cutE x = cutE c₁.cut) (rc : RecvCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) :
    GRel (honestDecide c₁ rc false h f4 σ y) (honestDecide (gset c₁ x m fl) rc false h f4 σ y) := by
  rw [honestDecide_gset]
  exact ⟨rfl, (erase_gset (honestDecide c₁ rc false h f4 σ y).2 x m fl
    (by rw [honestDecide_cut c₁ rc false h f4 σ y]; exact hx)).symm⟩

theorem flight6Core_gset (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    flight6Core (gset c x m fl) lab σ f6 =
      ((flight6Core c lab σ f6).1, gset (flight6Core c lab σ f6).2 x m fl) := by
  unfold flight6Core
  simp only [gset_fin, gset_b, gset_ab, gset_sc, gset_T]
  rcases c.fin with _ | fin
  · rcases c.b with _ | b <;> rcases c.ab with _ | ab
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases Receiver.output c.T (c.sc b ab).recv σ (some lab) (some f6) with _ | o <;> rfl
  · rfl

theorem flight6Core_cut (c : Core P) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    (flight6Core c lab σ f6).2.cut = c.cut := by
  unfold flight6Core
  rcases c.fin with _ | fin
  · rcases c.b with _ | b <;> rcases c.ab with _ | ab
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases Receiver.output c.T (c.sc b ab).recv σ (some lab) (some f6) with _ | o <;> rfl
  · rfl

theorem flight6Core_rel (c : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (hx : cutE x = cutE c.cut) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    GRel (flight6Core c lab σ f6) (flight6Core (gset c x m fl) lab σ f6) := by
  rw [flight6Core_gset]
  exact ⟨rfl, (erase_gset (flight6Core c lab σ f6).2 x m fl
    (by rw [flight6Core_cut c lab σ f6]; exact hx)).symm⟩

theorem inputCore_rel (y : BatchInput P) (c : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) (hx : cutE x = cutE c.cut) :
    GRel (inputCore y c) (inputCore y (gset c x m fl)) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  rcases σ' with _ | σ <;> cases y <;> exact rel_gset _ _ x m fl hx

/-! ### The leaves in lockstep -/

section Leaves

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_lockstep (c₁ : Core P) (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool)
    (hx : cutE x = cutE c₁.cut) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) :
    Lockstep GRel (simDecide scfg c₁ s false h f4 y)
        (simDecide scfg (gset c₁ x m fl) s false h f4 y) := by
  have ha : simAccept (gset c₁ x m fl).T s false (gset c₁ x m fl).eS (some h) (some f4) y =
      simAccept c₁.T s false c₁.eS (some h) (some f4) y :=
    simAccept_false _ _ _ _ _ _ _
  unfold simDecide
  rw [ha]
  by_cases hA : simAccept c₁.T s false c₁.eS (some h) (some f4) y = true
  · simp only [hA, ↓reduceIte]
    refine Lockstep.bind (Lockstep.refl (R := Eq) (fun _ => rfl) _) fun u u' hu => ?_
    subst hu
    exact .pure ⟨rfl, (erase_gset _ x m fl (by exact hx)).symm⟩
  · simp only [hA]
    exact .pure ⟨rfl, (erase_gset _ x m fl (by exact hx)).symm⟩

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem backStep_lockstep (bk : BackKind) (c₁ : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) (hx : cutE x = cutE c₁.cut) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) :
    Lockstep GRel (backStep scfg ⟨bk, false⟩ c₁ s h f4 σ y)
      (backStep scfg ⟨bk, false⟩ (gset c₁ x m fl) s h f4 σ y) := by
  cases bk
  · exact .pure (honestDecide_rel c₁ x m fl hx _ h f4 σ y)
  · by_cases hb : badAt c₁.T s (some f4)
    · simp only [backStep, gset_T, hb, ↓reduceIte]
      exact simDecide_lockstep scfg c₁ x m fl hx s h f4 y
    · simp only [backStep, gset_T, hb, ↓reduceIte]
      exact .pure (honestDecide_rel c₁ x m fl hx _ h f4 σ y)
  · exact simDecide_lockstep scfg c₁ x m fl hx s h f4 y

/-- **Every leaf in lockstep**: from `c` and `gset c x m fl`, on answers with the same read value,
the same draws, the same reply, `erase`-equal cores. -/
theorem leaf_lockstep (bk : BackKind) (r : Route P) (c : Core P)
    (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool) (hx : cutE x = cutE c.cut)
    (a a' : HAns P) (ha : a.2 = a'.2) :
    Lockstep GRel (leaf scfg ⟨bk, false⟩ r c a) (leaf scfg ⟨bk, false⟩ r (gset c x m fl) a') := by
  cases r with
  | stall via =>
    show Lockstep GRel (pure (none, upd via c)) (pure (none, upd via (gset c x m fl)))
    rw [upd_gset via c x m fl]
    exact .pure (rel_gset _ _ x m fl (by rw [upd_cut via c]; exact hx))
  | ret r => exact .pure (rel_gset _ _ x m fl hx)
  | f1 => exact .pure ⟨rfl, (erase_gset (front1 c).2 x m fl hx).symm⟩
  | f3 via h =>
    show Lockstep GRel (front3 (upd via c) h a.1) (front3 (upd via (gset c x m fl)) h a'.1)
    rw [upd_gset via c x m fl]
    unfold front3
    refine Lockstep.bind (Lockstep.refl (R := Eq) (fun _ => rfl) _) fun v v' hv => ?_
    subst hv
    exact .pure ⟨rfl, rfl⟩
  | dec via h f4 σ =>
    show Lockstep GRel (decision scfg ⟨bk, false⟩ (upd via c) h f4 σ a.2)
      (decision scfg ⟨bk, false⟩ (upd via (gset c x m fl)) h f4 σ a'.2)
    rw [upd_gset via c x m fl, ← ha, decision_eq, decision_eq]
    refine Lockstep.bind (Lockstep.refl (R := Eq) (fun _ => rfl) _) fun b b' hb => ?_
    subst hb
    refine Lockstep.bind (Lockstep.refl (R := Eq) (fun _ => rfl) _) fun ab ab' hab => ?_
    subst hab
    exact backStep_lockstep scfg bk (core1 (upd via c) b ab h f4 a.2) x _ _
      (by show cutE x = cutE (upd via c).cut; rw [upd_cut via c]; exact hx) _ h f4 σ a.2
  | f6 via lab σ f6 =>
    show Lockstep GRel (pure (flight6Core (upd via c) lab σ f6))
      (pure (flight6Core (upd via (gset c x m fl)) lab σ f6))
    rw [upd_gset via c x m fl]
    exact .pure (flight6Core_rel _ x m fl (by rw [upd_cut via c]; exact hx) lab σ f6)

theorem netStepC_lockstep (bk : BackKind) (c : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) (hx : cutE x = cutE c.cut) (q : NetQ P) (a a' : HAns P) (ha : a.2 = a'.2) :
    Lockstep GRel (netStepC scfg ⟨bk, false⟩ c q a)
      (netStepC scfg ⟨bk, false⟩ (gset c x m fl) q a') := by
  rw [netStepC_eq_leaf, netStepC_eq_leaf, route_gset]
  exact leaf_lockstep scfg bk (route c q) c x m fl hx a a' ha

end Leaves

/-! ### `UpToExtract` -/

section Upto

variable {W α β γ δ : Type}

/-- **Sequencing up to `extract`.** -/
theorem upto_bind {S : α → β → Prop} {R : γ → δ → Prop}
    {p₁ : ProbOracleComp (HashPorts P W) α} {p₂ : ProbOracleComp (HashPorts P W) β}
    (h : UpToExtract S p₁ p₂) {k₁ : α → ProbOracleComp (HashPorts P W) γ}
    {k₂ : β → ProbOracleComp (HashPorts P W) δ}
    (hk : ∀ a b, S a b → UpToExtract R (k₁ a) (k₂ b)) :
    UpToExtract R (p₁ >>= k₁) (p₂ >>= k₂) := by
  induction h with
  | pure hab => exact hk _ _ hab
  | sample k _ ih => exact .sample k ih
  | op op _ ih => exact .op op ih
  | query w _ ih => exact .query w ih
  | read p e _ ih => exact .read p e ih
  | extract t e _ ih => exact .extract t e ih

/-- **Samples in lockstep, then continuations up to `extract`.** -/
theorem upto_sample_bind {S : α → β → Prop} {R : γ → δ → Prop} {X₁ : ProbComp α}
    {X₂ : ProbComp β} (h : Lockstep S X₁ X₂) {k₁ : α → ProbOracleComp (HashPorts P W) γ}
    {k₂ : β → ProbOracleComp (HashPorts P W) δ}
    (hk : ∀ a b, S a b → UpToExtract R (k₁ a) (k₂ b)) :
    UpToExtract R (ProbOracleComp.sample X₁ >>= k₁) (ProbOracleComp.sample X₂ >>= k₂) := by
  induction h with
  | pure hab => exact hk _ _ hab
  | liftBind i _ ih => exact .sample i ih

/-- **A hash call, up to `extract`**: the same call, with the same read value. -/
theorem upto_callH (call : HCall P) :
    UpToExtract (fun a b : HAns P => a.2 = b.2) (callH (V := W) call) (callH call) := by
  cases call with
  | idle => exact .pure rfl
  | extract t => exact .extract t _ fun _ _ => .pure rfl
  | read p => exact .read p _ fun _ => .pure rfl

end Upto

/-! ### The ghost hypothesis -/

section Ghost

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

theorem netAct_upto (bk : BackKind) (c : Core P) (x : Option (P.Flight2 × Option P.Packet))
    (m fl : Bool) (hx : cutE x = cutE c.cut) (q : NetQ P) {V : Type} :
    UpToExtract GRel (netAct (V := V) scfg ⟨bk, false⟩ q c)
      (netAct (V := V) scfg ⟨bk, false⟩ q (gset c x m fl)) := by
  rw [netAct_eq, netAct_eq, netCall_gset]
  exact upto_bind (upto_callH _) fun a a' ha =>
    upto_sample_bind (netStepC_lockstep scfg bk c x m fl hx q a a' ha) fun r r' hr =>
      .pure ⟨congrArg Sum.inr hr.1, hr.2⟩

/-- **Every activation of `coreHandle`, from `c` and `gset c x m fl`, up to `extract`.** -/
theorem coreHandle_upto (bk : BackKind) (q : RIdx P) (c : Core P)
    (x : Option (P.Flight2 × Option P.Packet)) (m fl : Bool) (hx : cutE x = cutE c.cut) :
    UpToExtract GRel ((coreHandle scfg ⟨bk, false⟩ q).run c)
      ((coreHandle scfg ⟨bk, false⟩ q).run (gset c x m fl)) := by
  rcases q with ⟨i, y⟩ | y | nq
  · rw [coreHandle_party, coreHandle_party]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact .pure (rel_gset _ c x m fl hx)
    · simp only [hi, ite_false]
      exact .pure (inputCore_rel y c x m fl hx)
  · rw [coreHandle_adv, coreHandle_adv]
    exact .pure (rel_gset _ c x m fl hx)
  · cases nq with
    | deliver i => exact netAct_upto scfg bk c x m fl hx _
    | read i => exact netAct_upto scfg bk c x m fl hx _
    | inject i m' => exact netAct_upto scfg bk c x m fl hx _
    | ro q =>
      cases q with
      | mainQuery =>
        rw [coreHandle_main, coreHandle_main]
        exact .op _ fun _ => .pure (rel_gset _ c x m fl hx)
      | bindQuery =>
        rw [coreHandle_bind, coreHandle_bind]
        exact .query _ fun _ => .pure (rel_gset _ c x m fl hx)

variable [Nonempty P.Seed] (keyS : ProbComp P.KeyCoins)

/-- **The hypothesis of `run_erase` for the fixed-knob device** `SFix kn cfg`, for every `kn` with
`consistent = false`, with `g = erase`. -/
theorem ghost_hM (kn : Knobs) (hkn : kn.consistent = false) (cfg : HybCfg) :
    ∀ q (s s' : (SFix P keyS scfg kn cfg).State), erase s = erase s' →
      UpToExtract (fun x y => x.1 = y.1 ∧ erase x.2 = erase y.2)
        (((SFix P keyS scfg kn cfg).handle q).run s) (((SFix P keyS scfg kn cfg).handle q).run s')
            := by
  obtain ⟨bk, cons⟩ := kn
  dsimp only at hkn
  subst hkn
  intro q s s' hs
  obtain ⟨x, m, fl, rfl, hx⟩ := eq_gset_of_erase hs
  exact coreHandle_upto scfg bk q s x m fl hx

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Full = blind for the fixed-knob device**, `consistent = false`. -/
theorem SFix_erase (kn : Knobs) (hkn : kn.consistent = false) (cfg : HybCfg)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (σ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).run Y σ =
      ((SFix P keyS scfg kn cfg).comp (hashOfBlind (forget (extractableHash P)))).run Y σ :=
  run_erase (extractableHash P) (SFix P keyS scfg kn cfg) erase
    (ghost_hM scfg keyS kn hkn cfg) Y σ

/-- **Full = blind**, for every hybrid with `consistent = false`, on every closed program. -/
theorem SOuter_erase (cfg : HybCfg) (hc : cfg.consistent = false)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (σ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SOuter P keyS scfg cfg).comp (hashOf (extractableHash P))).run Y σ =
      ((SOuter P keyS scfg cfg).comp (hashOfBlind (forget (extractableHash P)))).run Y σ := by
  rw [SOuter_comp_run keyS scfg (hashOf (extractableHash P)),
    SOuter_comp_run keyS scfg (hashOfBlind (forget (extractableHash P)))]
  exact SFix_erase scfg keyS cfg.knobs hc cfg Y σ

end Ghost

/-! ### Steps 4b and 8b in the shape of `SenderCase` -/

section Exec

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (scfg : SimConfig P)
  (keyS : ProbComp P.KeyCoins)
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 4b**: at hybrid 4 (`h3`), the environment's composite with the full extractable oracle
runs as with the blind one. -/
theorem step4b
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h3).comp (hashOf (extractableHash P)))).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h3).comp (hashOfBlind (forget (extractableHash P))))).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => SOuter_erase scfg keyS HybCfg.h3 rfl Y σ) Z ρ

/-- **Step 8b**: at hybrid 8 (`h8`), the environment's composite with the full extractable oracle
runs as with the blind one. -/
theorem step8b
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h8).comp (hashOf (extractableHash P)))).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h8).comp (hashOfBlind (forget (extractableHash P))))).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => SOuter_erase scfg keyS HybCfg.h8 rfl Y σ) Z ρ

end Exec

end QromOT.BatchOTq.Sender.Mark
