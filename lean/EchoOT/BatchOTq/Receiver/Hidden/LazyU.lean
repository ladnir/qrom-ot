module

public import EchoOT.BatchOTq.Receiver.Hidden.Merge

/-!
# Step 6, side A: the rows-end salt world is the coupled machine's side A

Side A of the coupled machine (`CMA`) holds a hidden salt state with the coins `W`, `oM` and the
spare table `U` drawn at init, and applies the main gate of `tabA n f`. The rows-end salt world
(`SaltEnd`) holds `Δ`, a current table and a spare table. They are compared through one **lazy
world** `LZ`, by two kernel steps (`QMachine.run_eq_of_kernel`):

* before flight 6, `LZ` is in a state `pre k cur`: the rows-end core `k` (with `Δ = k.x`) and the
  current table `cur`; it runs the rows-end core on `cur` and applies the gate of `cur`;
* at the activation that sends flight 6, it draws `z = (W₀, U, oM)` uniformly and moves to
  `post (fillB k cur z)`, after the coupled machine's activation from the side-A state
  `fillB k cur z = ⟨true, Δ, ⟨k.relab (readW k.r Δ cur, oM) k.ζ, emb k.r Δ W₀ cur, U⟩⟩`;
* after flight 6, in `post s`, it runs the coupled machine's side A.

**(a) `SaltEnd = LZ`** (`saltEnd_eq_LZ`), with the kernel that fills in the spare table: `pre k cur`
goes to `⟨k, cur, U'⟩` for a uniform `U'`, and `post s` to the rows-end state `⟨s.f.core` with
`Δ = s.n, tabA s.n s.f, tabA s.n s.f⟩`. At the activation that sends flight 6, side A's table is
`cur` with the slice of `ζ` taken from `setOut ζ (cxf r f5 Δ) (oM - mbar) U` (`tabA_fire`), which
is uniform for uniform `U` and `oM` (`uniform_bind_setOut`), and the rows-end flight 6 from that
table is the hidden flight 6 (`f6D_setOut`).

**(b) `CMA = LZ`** (`CMA_eq_LZ`), with the kernel `fillB`. Before flight 6, side A's table is
`emb r Δ W cur'` for the hidden current table `cur' = emb r Δ W₀ cur` and `W = readW r Δ cur`,
which is `cur` (`emb_readW_emb`); the hidden core reads `cur'` only where it agrees with `cur`, and
its tags from `cur'` and `W` are the rows-end tags from `cur` (`tagsO_emb`). At init, `(cur', W)`
is uniform for uniform `(cur, W₀)` (`uniform_bind_emb`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Hidden

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open EchoOT.BatchOTq.Receiver.SaltFlat (RQ FState flatStep flatMachine initSalt saltWorld
  flatStep_fire flatStep_noFire flatStep_one)
open EchoOT.BatchOTq.Receiver.HiddenSpike (OddL WTab emb tagsD tagsO hiddenF6 mbar cxf setOut)
open EchoOT.BatchOTq.Receiver.Bind (KStep KKeep kstep_sample kstep_query keep_sample keep_query)

variable {P : Params} {R : RowsPart P} {X Y : Type}

/-! ### Activations of a member of the family on a flat state -/

theorem flatStep_hFire (F : SendF P X) (q : RQ P) (k : HState P R X) (T U : P.Table)
    (hk : k.phase.isDone = false) (hf : (hStep F q T k).2.phase.isDone = true) :
    flatStep (hCore R F) q ⟨k, T, U⟩ = ((hStep F q (G T U k.ζ) k).1,
      ⟨(hStep F q (G T U k.ζ) k).2, G T U k.ζ, G T U k.ζ⟩) :=
  flatStep_fire _ q k T U hk hf

theorem flatStep_hNoFire (F : SendF P X) (q : RQ P) (k : HState P R X) (T U : P.Table)
    (hf : (hStep F q T k).2.phase.isDone = false) :
    flatStep (hCore R F) q ⟨k, T, U⟩ = ((hStep F q T k).1, ⟨(hStep F q T k).2, T, U⟩) :=
  flatStep_noFire _ q k T U hf

theorem flatStep_hDone (F : SendF P X) (q : RQ P) (k : HState P R X) (T U : P.Table)
    (hk : k.phase.isDone = true) :
    flatStep (hCore R F) q ⟨k, T, U⟩ = ((hStep F q T k).1, ⟨(hStep F q T k).2, T, U⟩) := by
  unfold flatStep
  split_ifs with h
  · exact absurd (hk.symm.trans h.1) (by simp)
  · rfl

theorem flatStep_hOne (F : SendF P X) (q : RQ P) (k : HState P R X) (V : P.Table) :
    flatStep (hCore R F) q ⟨k, V, V⟩ = ((hStep F q V k).1, ⟨(hStep F q V k).2, V, V⟩) :=
  flatStep_one _ q k V

@[simp] theorem HState.relab_r (k : HState P R X) (y : Y) (ζ' : P.OutSalt) :
    (k.relab y ζ').r = k.r := rfl

@[simp] theorem HState.relab_ζ (k : HState P R X) (y : Y) (ζ' : P.OutSalt) :
    (k.relab y ζ').ζ = ζ' := rfl

@[simp] theorem HState.relab_x (k : HState P R X) (y : Y) (ζ' : P.OutSalt) :
    (k.relab y ζ').x = y := rfl

/-- The flight an activation hands the sender depends on the state only through `rOut`. -/
theorem Proc.unique {q : RQ P} {k k' : HState P R X} {m m' : Flight P} {kk kk'}
    (h : Proc q k m kk) (h' : Proc q k' m' kk') (hr : k.rOut = k'.rOut) : m = m' := by
  rcases h with ⟨rfl, h1, -⟩ | ⟨rfl, -⟩ <;> rcases h' with ⟨h2, h3, -⟩ | ⟨h2, -⟩
  · rw [hr, h3] at h1
    exact (Option.some.inj h1).symm
  · cases h2
  · cases h2
  · cases h2
    rfl

theorem Proc.relab {q : RQ P} {k : HState P R X} {m : Flight P} {kk} (h : Proc q k m kk) (y : Y)
    (ζ' : P.OutSalt) : Proc q (k.relab y ζ') m (kk.relab y ζ') := by
  rcases h with ⟨rfl, h1, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, h1, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Side A's table depends on the hidden state only through the labels, the out-salt, the coin,
the phase and the current table. -/
theorem tabA_congr (n : OddL P) {f f' : FState P (HState P R (HX P))}
    (hr : f'.core.r = f.core.r) (hζ : f'.core.ζ = f.core.ζ) (hx : f'.core.x = f.core.x)
    (hph : f'.core.phase = f.core.phase) (hc : f'.cur = f.cur) : tabA n f' = tabA n f := by
  simp only [tabA, vw, postOf, hr, hζ, hx, hph, hc]

/-! ### The lazy world -/

variable (P R) in
/-- The state of the lazy world: before flight 6, a rows-end core and the current table; after it,
a state of the coupled machine. -/
inductive LState : Type
  /-- Before flight 6: the rows-end core `k` (with `Δ = k.x`) and the current table. -/
  | pre (k : HState P R (OddL P)) (cur : P.Table)
  /-- After flight 6: a state of the coupled machine. -/
  | post (s : CState P R)

variable (P) in
/-- The coins drawn at flight 6: `W₀`, the spare table `U` and `oM`. -/
abbrev ZC : Type := WTab P × P.Table × (Fin P.n → P.M)

/-- **The side-A state** of the coupled machine from a rows-end core `k` and a current table `cur`,
at `z = (W₀, U, oM)`: the hidden coin is `(readW k.r Δ cur, oM)`, the hidden current table is
`emb k.r Δ W₀ cur`, the spare table is `U`, and the nonce is `Δ = k.x`. -/
def fillB (k : HState P R (OddL P)) (cur : P.Table) (z : ZC P) : CState P R :=
  ⟨true, k.x, ⟨k.relab (readW k.r k.x.1 cur, z.2.2) k.ζ, emb k.r k.x.1 z.1 cur, z.2.1⟩⟩

/-- Whether the rows-end activation `q` on `cur` sends flight 6. -/
def lzFire (q : RQ P) (k : HState P R (OddL P)) (cur : P.Table) : Bool :=
  (hStep (endF P) q cur k).2.phase.isDone

/-- The main table of the lazy world. -/
noncomputable def lzGate : LState P R → P.Table
  | .pre _ cur => cur
  | .post s => gateTab s

/-- The bind table of the lazy world. -/
def lzBt : LState P R → P.BindTable
  | .pre k _ => k.Hb
  | .post s => s.f.core.Hb

/-- The fill-in of `SaltEnd`'s state (kernel (a)). -/
noncomputable def fillA : LState P R → P.Table → FState P (HState P R (OddL P))
  | .pre k cur, U => ⟨k, cur, U⟩
  | .post s, _ => ⟨s.f.core.relab s.n s.f.core.ζ, tabA s.n s.f, tabA s.n s.f⟩

/-- The fill-in of `CMA`'s state (kernel (b)). -/
def fillL : LState P R → ZC P → CState P R
  | .pre k cur, z => fillB k cur z
  | .post s, _ => s

/-- The invariant of the lazy world: before flight 6 the core has not sent it; after it, the state
is on side A and has sent it. -/
def LInv : LState P R → Prop
  | .pre k _ => k.phase.isDone = false
  | .post s => s.side = true ∧ s.f.core.phase.isDone = true

section Machine

variable [Nonempty P.Table]

variable (P) in
/-- The law of the coins drawn at flight 6. -/
noncomputable def zS : ProbComp (ZC P) := do
  let W₀ ← ProbComp.uniform (WTab P)
  let U ← ProbComp.uniform P.Table
  let oM ← ProbComp.uniform (Fin P.n → P.M)
  return (W₀, U, oM)

theorem zS_eval : (zS P).eval = (PMF.uniformOfFintype (WTab P)).bind fun W₀ =>
    (PMF.uniformOfFintype P.Table).bind fun U =>
      (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM => PMF.pure (W₀, U, oM) := by
  simp only [zS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- **A classical activation of the lazy world.** -/
noncomputable def lzStep (q : RQ P) : LState P R → ProbComp (RSpec P q × LState P R)
  | .pre k cur =>
    if lzFire q k cur = true then do
      let z ← zS P
      return ((cStep q (fillB k cur z)).1, .post (cStep q (fillB k cur z)).2)
    else return ((hStep (endF P) q cur k).1, .pre (hStep (endF P) q cur k).2 cur)
  | .post s => return ((cStep q s).1, .post (cStep q s).2)

/-- A network activation of the lazy world. -/
noncomputable def lzNet : (q : NetQ P) → LState P R →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × LState P R)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P (lzGate s) Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P (lzBt s) Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s =>
    (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep (.inr (.inr (.deliver i))) s)
  | .read i, s =>
    (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep (.inr (.inr (.read i))) s)
  | .inject i m, s =>
    (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep (.inr (.inr (.inject i m))) s)

variable [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (P R) in
/-- The initial law of the lazy world: the rows-end core and a uniform current table. -/
noncomputable def lzInit : ProbComp (LState P R) := do
  let k ← kInitE P R
  let cur ← ProbComp.uniform P.Table
  return .pre k cur

variable (P R) in
/-- **The lazy world** of step 6. -/
noncomputable def LZ :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := LState P R
  init := lzInit P R
  handle
    | .inl x => fun s => (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep (.inl x) s)
    | .inr (.inl x) => fun s =>
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep (.inr (.inl x)) s)
    | .inr (.inr q) => fun s => lzNet q s

end Machine

/-! ### The activations, state by state -/

section Steps

/-- **Before flight 6, side A's hidden core is the rows-end core**: on an activation that does not
send flight 6, the coupled machine's side A from `fillB k cur z` replies as the rows-end core on
`cur`, and ends in `fillB` of its new state. -/
theorem cStep_fillB_noFire (hR : R.Admissible) (q : RQ P) (k : HState P R (OddL P))
    (cur : P.Table) (hf : lzFire q k cur = false) (z : ZC P) :
    cStep q (fillB k cur z) =
      ((hStep (endF P) q cur k).1, fillB (hStep (endF P) q cur k).2 cur z) := by
  obtain ⟨W₀, U, oM⟩ := z
  have hfH : (hStep (hidF P) q (emb k.r k.x.1 W₀ cur)
      (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2.phase.isDone = false := by
    rw [hStep_phase (endF P) (hidF P) cur _ k _ k.ζ q]
    exact hf
  have hrel := hStep_relab_noFire (endF P) (hidF P) cur (emb k.r k.x.1 W₀ cur) k
    (readW k.r k.x.1 cur, oM) k.ζ q hf fun f1 ρ _ =>
      ⟨hR cur _ (fun a ha _ => Receiver.HiddenSpike.emb_of_ne_bit _ _ _ _ a ha) _ _ _ _ _,
        tagsO_emb k.r k.η k.x W₀ cur ρ⟩
  obtain ⟨hr, -, -, hζ, hx⟩ := hStep_keep (endF P) q cur k
  have hc : cStep q (fillB k cur (W₀, U, oM)) =
      ((flatStep (hCore R (hidF P)) q ⟨k.relab (readW k.r k.x.1 cur, oM) k.ζ,
        emb k.r k.x.1 W₀ cur, U⟩).1, ⟨true, k.x, (flatStep (hCore R (hidF P)) q
          ⟨k.relab (readW k.r k.x.1 cur, oM) k.ζ, emb k.r k.x.1 W₀ cur, U⟩).2⟩) := rfl
  rw [hc, flatStep_hNoFire (hidF P) q _ _ U hfH, hrel]
  simp only [fillB, hr, hζ, hx]

/-- Before flight 6, side A's main table at `fillB k cur z` is `cur`. -/
theorem gateTab_fillB (k : HState P R (OddL P)) (cur : P.Table) (hk : k.phase.isDone = false)
    (z : ZC P) : gateTab (fillB k cur z) = cur := by
  change tabA k.x ⟨k.relab (readW k.r k.x.1 cur, z.2.2) k.ζ, emb k.r k.x.1 z.1 cur, z.2.1⟩ = cur
  rw [tabA_pre _ _ hk]
  exact emb_readW_emb _ _ _ _

/-- **The activation that sends flight 6.** From `fillB k cur (W₀, U, oM)`, side A's activation,
followed by the fill-in (a), is the rows-end salt world's activation from `⟨k, cur, U_E⟩` with
`U_E = setOut ζ (cxf r f5 Δ) (oM - mbar r msgs f5) U`. -/
theorem fire_a (q : RQ P) (k : HState P R (OddL P)) (cur : P.Table) (hk : k.phase.isDone = false)
    {f5 : P.Flight5} {msgs : P.Pairs} {kk : HState P R (OddL P)}
    (hp : Proc q k (.f5 f5) kk) (hph : k.phase = .wait5) (hm : k.msgs = some msgs) (z : ZC P) :
    ((cStep q (fillB k cur z)).1, fillA (.post (cStep q (fillB k cur z)).2) z.2.1) =
      flatStep (Cend P R) q ⟨k, cur, setOut k.ζ (cxf k.r f5 k.x.1)
        (fun j => z.2.2 j - mbar k.r msgs f5 j) z.2.1⟩ := by
  obtain ⟨W₀, U, oM⟩ := z
  have hfE : (hStep (endF P) q cur k).2.phase.isDone = true := by
    rw [hStep_fire_of_proc (endF P) hp hph hm cur]
    rfl
  have hfH : (hStep (hidF P) q (emb k.r k.x.1 W₀ cur)
      (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2.phase.isDone = true := by
    rw [hStep_phase (endF P) (hidF P) cur _ k _ k.ζ q]
    exact hfE
  have hpH := hp.relab (readW k.r k.x.1 cur, oM) k.ζ
  have hphH := hStep_fire_of_proc (hidF P) hpH hph hm
    (G (emb k.r k.x.1 W₀ cur) U k.ζ)
  obtain ⟨hr, -, -, hζ, hx⟩ := hStep_keep (hidF P) q (G (emb k.r k.x.1 W₀ cur) U k.ζ)
    (k.relab (readW k.r k.x.1 cur, oM) k.ζ)
  -- the rows-end activation on `G cur U_E ζ` is the hidden one on `G (emb …) U ζ`
  have hrel : hStep (endF P) q (G cur (setOut k.ζ (cxf k.r f5 k.x.1)
      (fun j => oM j - mbar k.r msgs f5 j) U) k.ζ) k =
      ((hStep (hidF P) q (G (emb k.r k.x.1 W₀ cur) U k.ζ)
        (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).1,
        (hStep (hidF P) q (G (emb k.r k.x.1 W₀ cur) U k.ζ)
          (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2.relab k.x k.ζ) := by
    have := hStep_relab (hidF P) (endF P) (G (emb k.r k.x.1 W₀ cur) U k.ζ)
      (G cur (setOut k.ζ (cxf k.r f5 k.x.1) (fun j => oM j - mbar k.r msgs f5 j) U) k.ζ)
      (k.relab (readW k.r k.x.1 cur, oM) k.ζ) k.x k.ζ q (fun m kk' hp' => by
        have hm' : m = .f5 f5 := hp'.unique hpH rfl
        obtain ⟨hph', hms', hr', -, -, hζ', hx'⟩ := hp'.phase
        refine hSend_relab (hidF P) (endF P) _ _ kk' k.x k.ζ m ?_ ?_
        · intro f1 ρ h1 _
          have : HPhase.wait5 = HPhase.wait3 (P := P) f1 := hph.symm.trans (hph'.symm.trans h1)
          cases this
        · intro f5' msgs' _ hm5 hms
          rw [hm5] at hm'
          cases hm'
          have hmsg : some msgs' = some msgs := (hms.symm.trans hms').trans hm
          cases hmsg
          rw [hr', hζ', hx']
          exact congrArg (Prod.mk k.ζ) (f6D_setOut k.r k.ζ k.x _ _ oM U cur _))
    rwa [HState.relab_relab, HState.relab_self] at this
  simp only [HState.relab_r, HState.relab_ζ, HState.relab_x] at hr hζ hx
  -- side A's table right after flight 6
  have htab : tabA k.x ⟨(hStep (hidF P) q (G (emb k.r k.x.1 W₀ cur) U k.ζ)
      (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2, G (emb k.r k.x.1 W₀ cur) U k.ζ,
        G (emb k.r k.x.1 W₀ cur) U k.ζ⟩ =
      G cur (setOut k.ζ (cxf k.r f5 k.x.1) (fun j => oM j - mbar k.r msgs f5 j) U) k.ζ := by
    have := tabA_fire k.x _ cur U W₀ f5 msgs hphH (by rw [hx, hr])
    rw [hζ, hr, hx] at this
    exact this
  have hc : cStep q (fillB k cur (W₀, U, oM)) =
      ((flatStep (hCore R (hidF P)) q ⟨k.relab (readW k.r k.x.1 cur, oM) k.ζ,
        emb k.r k.x.1 W₀ cur, U⟩).1, ⟨true, k.x, (flatStep (hCore R (hidF P)) q
          ⟨k.relab (readW k.r k.x.1 cur, oM) k.ζ, emb k.r k.x.1 W₀ cur, U⟩).2⟩) := rfl
  rw [hc, flatStep_hFire (hidF P) q _ _ U hk hfH, flatStep_hFire (endF P) q k cur _ hk hfE, hrel]
  simp only [fillA, HState.relab_ζ, htab, hζ]

/-- **After flight 6, the rows-end salt world follows side A** through the fill-in (a). -/
theorem post_a (q : RQ P) (n : OddL P) (f : FState P (HState P R (HX P)))
    (hd : f.core.phase.isDone = true) (U : P.Table) :
    flatStep (Cend P R) q (fillA (.post ⟨true, n, f⟩) U) =
      ((cStep q ⟨true, n, f⟩).1, fillA (.post (cStep q ⟨true, n, f⟩).2) U) := by
  obtain ⟨kH, cur, sp⟩ := f
  have hrel := hStep_relab (hidF P) (endF P) cur (tabA n ⟨kH, cur, sp⟩) kH n kH.ζ q
    (fun m kk hp => by
      have hkk : kk.phase.isDone = true := by rw [hp.phase.1]; exact hd
      rw [hSend_done (endF P) _ _ m hkk, hSend_done (hidF P) _ _ m hkk])
  obtain ⟨hr, -, -, hζ, hx⟩ := hStep_keep (hidF P) q cur kH
  have hph := hStep_done_phase (hidF P) q cur kH hd
  have hc : cStep q ⟨true, n, ⟨kH, cur, sp⟩⟩ =
      ((flatStep (hCore R (hidF P)) q ⟨kH, cur, sp⟩).1,
        ⟨true, n, (flatStep (hCore R (hidF P)) q ⟨kH, cur, sp⟩).2⟩) := rfl
  have ha : fillA (.post ⟨true, n, ⟨kH, cur, sp⟩⟩) U =
      ⟨kH.relab n kH.ζ, tabA n ⟨kH, cur, sp⟩, tabA n ⟨kH, cur, sp⟩⟩ := rfl
  rw [ha, flatStep_hOne (endF P) q _ _, hrel, hc, flatStep_hDone (hidF P) q kH cur sp hd]
  show _ = (_, (⟨_, tabA n _, tabA n _⟩ : FState P (HState P R (OddL P))))
  rw [tabA_congr n (f := ⟨kH, cur, sp⟩) (f' := ⟨(hStep (hidF P) q cur kH).2, cur, sp⟩) hr hζ hx hph
    rfl, hζ]

end Steps

/-! ### The kernel identities -/

section Kernels

variable [Nonempty P.Table]

theorem eval_pure' {α : Type} (a : α) : (pure a : ProbComp α).eval = PMF.pure a := rfl

theorem map_const' {α β : Type} (p : PMF α) (f : α → β) (b : β) (hf : ∀ a, f a = b) :
    p.map f = PMF.pure b := by
  rw [show f = Function.const α b from funext hf]
  exact PMF.map_const p b

theorem lzStep_fire (q : RQ P) (k : HState P R (OddL P)) (cur : P.Table)
    (hf : lzFire q k cur = true) :
    (lzStep q (.pre k cur)).eval = (zS P).eval.bind fun z =>
      PMF.pure ((cStep q (fillB k cur z)).1, .post (cStep q (fillB k cur z)).2) := by
  simp only [lzStep, hf, ↓reduceIte, ProbComp.eval_bind]
  rfl

theorem lzStep_noFire (q : RQ P) (k : HState P R (OddL P)) (cur : P.Table)
    (hf : lzFire q k cur = false) :
    (lzStep q (.pre k cur)).eval =
      PMF.pure ((hStep (endF P) q cur k).1, .pre (hStep (endF P) q cur k).2 cur) := by
  simp only [lzStep, hf, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem lzStep_post (q : RQ P) (s : CState P R) :
    (lzStep q (.post s)).eval = PMF.pure ((cStep q s).1, .post (cStep q s).2) := rfl

/-- **The kernel identity (a)** at a classical activation. -/
theorem kA_eq (q : RQ P) (s : LState P R) (hs : LInv s) :
    (PMF.uniformOfFintype P.Table).bind (fun z =>
      (pure (flatStep (Cend P R) q (fillA s z)) : ProbComp _).eval) =
      (lzStep q s).eval.bind fun x =>
        (PMF.uniformOfFintype P.Table).map fun z => (x.1, fillA x.2 z) := by
  cases s with
  | pre k cur =>
    change k.phase.isDone = false at hs
    by_cases hf : lzFire q k cur = true
    · obtain ⟨f5, msgs, kk, hp, hph, hm⟩ := hStep_fire (endF P) q cur k hs hf
      have hR : (lzStep q (.pre k cur)).eval.bind (fun x =>
          (PMF.uniformOfFintype P.Table).map fun z => (x.1, fillA x.2 z)) =
          (PMF.uniformOfFintype (WTab P)).bind fun W₀ => (PMF.uniformOfFintype P.Table).bind
            fun U => (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM =>
              PMF.pure (flatStep (Cend P R) q ⟨k, cur, setOut k.ζ (cxf k.r f5 k.x.1)
                (fun j => oM j - mbar k.r msgs f5 j) U⟩) := by
        rw [lzStep_fire q k cur hf, zS_eval]
        simp only [PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun W₀ => congrArg _ (funext fun U =>
          congrArg _ (funext fun oM => ?_)))
        rw [← fire_a q k cur hs hp hph hm (W₀, U, oM)]
        exact map_const' _ _ _ fun _ => rfl
      have hU := uniform_bind_setOut k.ζ (cxf k.r f5 k.x.1) (mbar k.r msgs f5)
        (fun U => PMF.pure (flatStep (Cend P R) q ⟨k, cur, U⟩))
      rw [hR, hU, PMF.bind_const]
      rfl
    · rw [Bool.not_eq_true] at hf
      calc _ = (PMF.uniformOfFintype P.Table).bind (fun U => PMF.pure
            ((hStep (endF P) q cur k).1, fillA (.pre (hStep (endF P) q cur k).2 cur) U)) :=
            congrArg _ (funext fun U => congrArg PMF.pure (flatStep_hNoFire (endF P) q k cur U hf))
        _ = _ := by rw [lzStep_noFire q k cur hf, PMF.pure_bind]; rfl
  | post s =>
    obtain ⟨side, n, f⟩ := s
    obtain ⟨hside, hd⟩ := hs
    subst hside
    calc _ = (PMF.uniformOfFintype P.Table).bind (fun U => PMF.pure
          ((cStep q ⟨true, n, f⟩).1, fillA (.post (cStep q ⟨true, n, f⟩).2) U)) :=
          congrArg _ (funext fun U => congrArg PMF.pure (post_a q n f hd U))
      _ = _ := by rw [lzStep_post, PMF.pure_bind]; rfl

/-- **The kernel identity (b)** at a classical activation. -/
theorem kB_eq (hR : R.Admissible) (q : RQ P) (s : LState P R) (hs : LInv s) :
    (zS P).eval.bind (fun z => (pure (cStep q (fillL s z)) : ProbComp _).eval) =
      (lzStep q s).eval.bind fun x => (zS P).eval.map fun z => (x.1, fillL x.2 z) := by
  cases s with
  | pre k cur =>
    change k.phase.isDone = false at hs
    by_cases hf : lzFire q k cur = true
    · rw [lzStep_fire q k cur hf, PMF.bind_bind]
      refine congrArg _ (funext fun z => ?_)
      rw [PMF.pure_bind]
      exact (PMF.map_const _ _).symm
    · rw [Bool.not_eq_true] at hf
      calc _ = (zS P).eval.bind (fun z => PMF.pure
            ((hStep (endF P) q cur k).1, fillL (.pre (hStep (endF P) q cur k).2 cur) z)) :=
            congrArg _ (funext fun z => congrArg PMF.pure (cStep_fillB_noFire hR q k cur hf z))
        _ = _ := by rw [lzStep_noFire q k cur hf, PMF.pure_bind]; rfl
  | post s =>
    calc _ = (zS P).eval.bind (fun _ => PMF.pure (cStep q s)) := rfl
      _ = PMF.pure (cStep q s) := PMF.bind_const _ _
      _ = _ := by
        rw [lzStep_post, PMF.pure_bind]
        exact (PMF.map_const _ _).symm

/-- **The invariant** is kept by the classical activations of the lazy world. -/
theorem lz_keep_cl (q : RQ P) (s : LState P R) (hs : LInv s) :
    ∀ x ∈ (lzStep q s).eval.support, LInv x.2 := by
  cases s with
  | pre k cur =>
    change k.phase.isDone = false at hs
    by_cases hf : lzFire q k cur = true
    · rw [lzStep_fire q k cur hf]
      intro x hx
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨⟨W₀, U, oM⟩, -, hx⟩ := hx
      rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨rfl, ?_⟩
      have hfH : (hStep (hidF P) q (emb k.r k.x.1 W₀ cur)
          (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2.phase.isDone = true := by
        rw [hStep_phase (endF P) (hidF P) cur _ k _ k.ζ q]
        exact hf
      show (flatStep (hCore R (hidF P)) q ⟨k.relab (readW k.r k.x.1 cur, oM) k.ζ,
        emb k.r k.x.1 W₀ cur, U⟩).2.core.phase.isDone = true
      rw [flatStep_hFire (hidF P) q _ _ U hs hfH]
      show (hStep (hidF P) q _ (k.relab (readW k.r k.x.1 cur, oM) k.ζ)).2.phase.isDone = true
      rw [hStep_phase (endF P) (hidF P) cur _ k _ k.ζ q]
      exact hf
    · rw [Bool.not_eq_true] at hf
      rw [lzStep_noFire q k cur hf]
      intro x hx
      rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hf
  | post s =>
    obtain ⟨side, n, ⟨kH, cur, sp⟩⟩ := s
    obtain ⟨hside, hd⟩ := hs
    subst hside
    rw [lzStep_post]
    intro x hx
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨rfl, ?_⟩
    show (flatStep (hCore R (hidF P)) q ⟨kH, cur, sp⟩).2.core.phase.isDone = true
    rw [flatStep_hDone (hidF P) q kH cur sp hd]
    show (hStep (hidF P) q cur kH).2.phase.isDone = true
    rw [hStep_done_phase (hidF P) q cur kH hd]
    exact hd

end Kernels

/-! ### The two kernel steps -/

section Bridges

variable [Nonempty P.Table] [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]

theorem kstepA_main (s : LState P R) (hs : LInv s) :
    KStep (SaltEnd P R) (LZ P R) (fun s => (PMF.uniformOfFintype P.Table).map (fillA s))
      (.inr (.inr (.ro .mainQuery))) s := by
  cases s with
  | pre k cur =>
    exact kstep_query (SaltEnd P R) (LZ P R) _ fillA _ (.pre k cur)
      (mainGateOp P cur Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl
  | post s =>
    obtain ⟨side, n, f⟩ := s
    obtain ⟨hside, -⟩ := hs
    subst hside
    exact kstep_query (SaltEnd P R) (LZ P R) _ fillA _ (.post ⟨true, n, f⟩)
      (mainGateOp P (tabA n f) Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl

theorem kstepA_bind (s : LState P R) :
    KStep (SaltEnd P R) (LZ P R) (fun s => (PMF.uniformOfFintype P.Table).map (fillA s))
      (.inr (.inr (.ro .bindQuery))) s := by
  cases s with
  | pre k cur =>
    exact kstep_query (SaltEnd P R) (LZ P R) _ fillA _ (.pre k cur)
      (bindGateOp P k.Hb Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl
  | post s =>
    exact kstep_query (SaltEnd P R) (LZ P R) _ fillA _ (.post s)
      (bindGateOp P s.f.core.Hb Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl

theorem kstepA_cl (q : RQ P) (s : LState P R) (hs : LInv s)
    (h₁ : ∀ z, ((SaltEnd P R).handle q).run (fillA s z) =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (pure (flatStep (Cend P R) q (fillA s z))))
    (h₂ : ((LZ P R).handle q).run s =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep q s)) :
    KStep (SaltEnd P R) (LZ P R) (fun s => (PMF.uniformOfFintype P.Table).map (fillA s)) q s :=
  kstep_sample (SaltEnd P R) (LZ P R) _ fillA q s id
    (fun s₁ => pure (flatStep (Cend P R) q s₁)) (lzStep q s) h₁ h₂ (kA_eq q s hs)

/-- **The step hypothesis of (a).** -/
theorem kstepA (q : RQ P) (s : LState P R) (hs : LInv s) :
    KStep (SaltEnd P R) (LZ P R) (fun s => (PMF.uniformOfFintype P.Table).map (fillA s)) q s := by
  rcases q with x | x | q
  · exact kstepA_cl _ s hs (fun _ => rfl) rfl
  · exact kstepA_cl _ s hs (fun _ => rfl) rfl
  · rcases q with i | i | ⟨i, m⟩ | c
    · exact kstepA_cl _ s hs (fun _ => rfl) rfl
    · exact kstepA_cl _ s hs (fun _ => rfl) rfl
    · exact kstepA_cl _ s hs (fun _ => rfl) rfl
    · rcases c with _ | _
      · exact kstepA_main s hs
      · exact kstepA_bind s

theorem kstepB_main' (s : LState P R) (hs : LInv s) :
    KStep (CMA P R) (LZ P R) (fun s => (zS P).eval.map (fillL s))
      (.inr (.inr (.ro .mainQuery))) s := by
  cases s with
  | pre k cur =>
    change k.phase.isDone = false at hs
    refine kstep_query (CMA P R) (LZ P R) _ fillL _ (.pre k cur)
      (mainGateOp P cur Function.Embedding.inr) (Sum.inr none) (fun z => ?_) rfl
    change cNet (.ro .mainQuery) (fillB k cur z) = _
    simp only [cNet]
    rw [gateTab_fillB k cur hs z]
    rfl
  | post s =>
    exact kstep_query (CMA P R) (LZ P R) _ fillL _ (.post s)
      (mainGateOp P (gateTab s) Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl

theorem kstepB_bind' (s : LState P R) :
    KStep (CMA P R) (LZ P R) (fun s => (zS P).eval.map (fillL s))
      (.inr (.inr (.ro .bindQuery))) s := by
  cases s with
  | pre k cur =>
    exact kstep_query (CMA P R) (LZ P R) _ fillL _ (.pre k cur)
      (bindGateOp P k.Hb Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl
  | post s =>
    exact kstep_query (CMA P R) (LZ P R) _ fillL _ (.post s)
      (bindGateOp P s.f.core.Hb Function.Embedding.inr) (Sum.inr none) (fun _ => rfl) rfl

theorem kstepB_cl' (hR : R.Admissible) (q : RQ P) (s : LState P R) (hs : LInv s)
    (h₁ : ∀ z, ((CMA P R).handle q).run (fillL s z) =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (pure (cStep q (fillL s z))))
    (h₂ : ((LZ P R).handle q).run s =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (lzStep q s)) :
    KStep (CMA P R) (LZ P R) (fun s => (zS P).eval.map (fillL s)) q s :=
  kstep_sample (CMA P R) (LZ P R) _ fillL q s id
    (fun s₁ => pure (cStep q s₁)) (lzStep q s) h₁ h₂ (kB_eq hR q s hs)

/-- **The step hypothesis of (b).** -/
theorem kstepB' (hR : R.Admissible) (q : RQ P) (s : LState P R) (hs : LInv s) :
    KStep (CMA P R) (LZ P R) (fun s => (zS P).eval.map (fillL s)) q s := by
  rcases q with x | x | q
  · exact kstepB_cl' hR _ s hs (fun _ => rfl) rfl
  · exact kstepB_cl' hR _ s hs (fun _ => rfl) rfl
  · rcases q with i | i | ⟨i, m⟩ | c
    · exact kstepB_cl' hR _ s hs (fun _ => rfl) rfl
    · exact kstepB_cl' hR _ s hs (fun _ => rfl) rfl
    · exact kstepB_cl' hR _ s hs (fun _ => rfl) rfl
    · rcases c with _ | _
      · exact kstepB_main' s hs
      · exact kstepB_bind' s

/-- The lazy world keeps its invariant. -/
theorem lz_keep (q : RQ P) (s : LState P R) (hs : LInv s) : KKeep (LZ P R) LInv q s := by
  rcases q with x | x | q
  · exact keep_sample (LZ P R) LInv _ s id (lzStep _ s) rfl (lz_keep_cl _ s hs)
  · exact keep_sample (LZ P R) LInv _ s id (lzStep _ s) rfl (lz_keep_cl _ s hs)
  · rcases q with i | i | ⟨i, m⟩ | c
    · exact keep_sample (LZ P R) LInv _ s id (lzStep _ s) rfl (lz_keep_cl _ s hs)
    · exact keep_sample (LZ P R) LInv _ s id (lzStep _ s) rfl (lz_keep_cl _ s hs)
    · exact keep_sample (LZ P R) LInv _ s id (lzStep _ s) rfl (lz_keep_cl _ s hs)
    · rcases c with _ | _
      · exact keep_query (LZ P R) LInv _ s (mainGateOp P (lzGate s) Function.Embedding.inr)
          (Sum.inr none) rfl hs
      · exact keep_query (LZ P R) LInv _ s (bindGateOp P (lzBt s) Function.Embedding.inr)
          (Sum.inr none) rfl hs

omit [Nonempty P.Table] [Nonempty (OddL P)] in
theorem kInit_phase {xS : ProbComp X} {k : HState P R X} (hk : k ∈ (kInit R xS).eval.support) :
    k.phase = .wait1 := by
  simp only [kInit, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hk
  obtain ⟨b, -, x, -, ζ, -, hk⟩ := hk
  rw [eval_pure', PMF.support_pure, Set.mem_singleton_iff] at hk
  subst hk
  rfl

/-- The lazy world starts in its invariant. -/
theorem lzInit_inv (s : LState P R) (hs : s ∈ (lzInit P R).eval.support) : LInv s := by
  simp only [lzInit, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨k, hk, cur, -, hs⟩ := hs
  rw [eval_pure', PMF.support_pure, Set.mem_singleton_iff] at hs
  subst hs
  show k.phase.isDone = false
  rw [kInit_phase hk]
  rfl

/-- The kernel (a) carries the lazy world's initial law to the rows-end salt world's. -/
theorem initA_eq : (SaltEnd P R).init.eval =
    (LZ P R).init.eval.bind fun s => (PMF.uniformOfFintype P.Table).map (fillA s) := by
  show (initSalt (kInitE P R)).eval = (lzInit P R).eval.bind fun s : LState P R =>
    (PMF.uniformOfFintype P.Table).map (fillA s)
  simp only [initSalt, lzInit, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
    eval_pure', PMF.pure_bind]
  rfl

/-- Side A's initial law after the base coins `b`: `W`, `oM`, the out-salt, the two tables, the
nonce. -/
noncomputable def initAL (b : HBase P R) : PMF (CState P R) :=
  (PMF.uniformOfFintype (WTab P)).bind fun W =>
    (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM =>
      (PMF.uniformOfFintype P.OutSalt).bind fun ζ =>
        (PMF.uniformOfFintype P.Table).bind fun T =>
          (PMF.uniformOfFintype P.Table).bind fun U =>
            (PMF.uniformOfFintype (OddL P)).bind fun n =>
              PMF.pure ⟨true, n, ⟨mkH b (W, oM) ζ, T, U⟩⟩

/-- The lazy world's initial law after the base coins `b`, through the kernel (b). -/
noncomputable def initAR (b : HBase P R) : PMF (CState P R) :=
  (PMF.uniformOfFintype (OddL P)).bind fun Δ =>
    (PMF.uniformOfFintype P.OutSalt).bind fun ζ =>
      (PMF.uniformOfFintype P.Table).bind fun cur =>
        (PMF.uniformOfFintype (WTab P)).bind fun W₀ =>
          (PMF.uniformOfFintype P.Table).bind fun U =>
            (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM =>
              PMF.pure (fillB (mkH b Δ ζ) cur (W₀, U, oM))

omit [Nonempty P.Salt] in
/-- **The change of variables at init** (part (i)): for uniform `cur` and `W₀`, the pair
`(emb r Δ W₀ cur, readW r Δ cur)` is uniform; the remaining draws are independent. -/
theorem initAL_eq_initAR (b : HBase P R) : initAL b = initAR b := by
  have hR : initAR b = (PMF.uniformOfFintype (OddL P)).bind fun Δ =>
      (PMF.uniformOfFintype P.OutSalt).bind fun ζ =>
        (PMF.uniformOfFintype P.Table).bind fun T =>
          (PMF.uniformOfFintype (WTab P)).bind fun W =>
            (PMF.uniformOfFintype P.Table).bind fun U =>
              (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM =>
                PMF.pure (⟨true, Δ, ⟨mkH b (W, oM) ζ, T, U⟩⟩ : CState P R) := by
    unfold initAR
    refine congrArg _ (funext fun Δ => congrArg _ (funext fun ζ => ?_))
    exact uniform_bind_emb b.1 Δ.1 (fun T W => (PMF.uniformOfFintype P.Table).bind fun U =>
      (PMF.uniformOfFintype (Fin P.n → P.M)).bind fun oM =>
        PMF.pure (⟨true, Δ, ⟨mkH b (W, oM) ζ, T, U⟩⟩ : CState P R))
  rw [hR]
  unfold initAL
  simp only [PMF.bind_comm (q := PMF.uniformOfFintype (OddL P))]
  simp only [PMF.bind_comm (p := PMF.uniformOfFintype (WTab P))]
  simp only [PMF.bind_comm (p := PMF.uniformOfFintype (Fin P.n → P.M))]

/-- The kernel (b) carries the lazy world's initial law to side A's. -/
theorem initB_eq_LZ : (CMA P R).init.eval =
    (LZ P R).init.eval.bind fun s => (zS P).eval.map (fillL s) := by
  show (initCM P R true).eval = (lzInit P R).eval.bind fun s : LState P R =>
    (zS P).eval.map (fillL s)
  have hL : (initCM P R true).eval = (baseS R).eval.bind initAL := by
    simp only [initCM, initSalt, kInit, xH, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_bind, eval_pure', PMF.pure_bind]
    rfl
  have hR : ((lzInit P R).eval.bind fun s : LState P R => (zS P).eval.map (fillL s)) =
      (baseS R).eval.bind initAR := by
    simp only [lzInit, kInit, xE, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind,
      eval_pure', PMF.pure_bind, zS_eval, PMF.map_bind, PMF.pure_map]
    rfl
  rw [hL, hR]
  exact congrArg _ (funext initAL_eq_initAR)

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **(b): side A of the coupled machine is the lazy world.** -/
theorem CMA_eq_LZ (hR : R.Admissible) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (CMA P R).run Y ρ = (LZ P R).run Y ρ :=
  QMachine.run_eq_of_kernel (CMA P R) (LZ P R) LInv (fun s => (zS P).eval.map (fillL s))
    (fun q s hs _ oracle t => kstepB' hR q s hs oracle t)
    (fun q s hs _ oracle t => lz_keep q s hs oracle t) initB_eq_LZ lzInit_inv Y ρ

/-- **(a): the rows-end salt world is the lazy world.** -/
theorem saltEnd_eq_LZ (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SaltEnd P R).run Y ρ = (LZ P R).run Y ρ :=
  QMachine.run_eq_of_kernel (SaltEnd P R) (LZ P R) LInv
    (fun s => (PMF.uniformOfFintype P.Table).map (fillA s))
    (fun q s hs _ oracle t => kstepA q s hs oracle t)
    (fun q s hs _ oracle t => lz_keep q s hs oracle t) initA_eq lzInit_inv Y ρ

end Bridges

end EchoOT.BatchOTq.Receiver.Hidden
