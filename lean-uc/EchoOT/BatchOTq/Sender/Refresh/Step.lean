module

public import EchoOT.BatchOTq.Sender.Pilot
public import EchoOT.BatchOTq.Oracle.Refresh
public import EchoOT.BatchOTq.Sender.Statement

/-!
# Steps 2 and 10 of the corrupt-sender chain: the refresh of the main table

The hybrids `{cfg with refresh := false}` and `{cfg with refresh := true}` (with `cfg.vLazy =
false`) differ only in the refresh slot of the initial core: `off` on the first, `eager v` on the
second, where `v` is the uniform fresh slice of `drawAll`. At the flight-3 activation (`front3`) the
second overwrites the seed slice of `ρ` in the main table by `v`. Every program `Y` on the routed
interface whose coherent main-table queries cost at most `Qm` puts probabilities within
`2 Qm / √|Seed|` on every event, from every state of its wires, in front of the two hybrids with the
plain packet hash (`refresh_step`).

## The proof

`QMachine.abs_sub_run_withInit_le` on the flat machines `SFlat kn cfg` (one machine, two inits),
with the nonce `ρ`:

* **Relation** (`RefreshRel`, from `Pilot.lean`): one core `c` before flight 3, one fresh slice `v`
  and one packet hash `Hb`; side A (no refresh) is in `refreshA c v ρ` (the slice of `ρ` already
  overwritten by `v`, no refresh pending), side B (refresh) in `refreshB c v ρ` (the slot holds
  `v`).
* **Coupling** (`refresh_handlerCoupled`): the main-table gate is coupled with energy constant `2`
  over `ρ` (`pilot_refresh_mainGate`, from `mainEnergy_seed`); every other activation before the
  trigger is one deterministic step on both sides that keeps the relation (the party port, the
  packet-hash gate, the network activations other than the trigger, flight 1 included, where the
  programming of the four cells commutes with the slice: `front1_refreshA`); the trigger, the
  flight-3 activation, makes the two sides equal (`front3_refresh`).
* **Initial laws** (`SFlat_init_eval_B`, `SFlat_init_eval_A`): both draw `x = (Hb, d)` from
  `drawLaw`, then a uniform seed `ρ`, and start in `stateA x ρ`, `stateB x ρ`. Side B is a
  resampling of `ρ` (`drawAll_bind_seed`); side A also needs the change of variables
  `T₀ ↦ (seedSlice ρ).piecewise v T₀` of the uniform initial table (`drawAll_bind_piecewise`, by
  `uniform_bind_piecewise`), which commutes with the programming of the cells
  (`programFirst_piecewise_seedSlice`, `keysOf_piecewise`).

## The constant

`2 Qm / √|Seed|`, the plan's constant. `Qm` counts every coherent main-table query of the whole run
(after the refresh too), as in the receiver's `stepSalt`; the old `refreshLoss` counted only those
of the stages `pre` and flight 2.

## Main results

* `refresh_handlerCoupled`, `refresh_flat`, `refresh_step` (the general lemma, symmetric in the two
  values of `refresh`), `refresh_step_exec` (the composite of `SenderCase`).
* `step2S` (`h1` → `h2`), `step10S` (`h9E` → `h10`), and `step2S_exec`, `step10S_exec`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Refresh

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

variable {P : Params}

/-! ### The seed slice and the programming of the cells -/

/-- The seed slice does not contain the row setup. -/
theorem setup_piecewise_seedSlice (ρ : P.Seed) (v T : P.Table) (i : P.Row) :
    Params.Table.setup ((P.seedSlice ρ).piecewise v T) i = T.setup i := by
  have hn : (⟨.setupRow, i⟩ : P.Addr) ∉ P.seedSlice ρ := by
    simp only [Params.seedSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => Option.some_ne_none ρ h.symm
  simp only [Params.Table.setup, Finset.piecewise_eq_of_notMem _ _ _ hn]

/-- The keys of the cells do not see the seed slice. -/
theorem keysOf_piecewise (ρ : P.Seed) (v T : P.Table) (b : Option (P.Row → ZMod 2))
    (k : P.Row × ZMod 2 → P.KeyCoins) (K : Option (P.Row → P.Key)) :
    keysOf ((P.seedSlice ρ).piecewise v T) b k K = keysOf T b k K := by
  funext i a
  simp only [keysOf, setup_piecewise_seedSlice]

/-- Programming the cells on the refreshed table is refreshing the programmed table. -/
theorem programFirst_keysOf_piecewise (ρ : P.Seed) (v T : P.Table) (f1 : P.Flight1)
    (z : P.Row → ZMod 2 → P.Pad) (b : Option (P.Row → ZMod 2)) (k : P.Row × ZMod 2 → P.KeyCoins)
    (K : Option (P.Row → P.Key)) :
    programFirst ((P.seedSlice ρ).piecewise v T) f1 z (keysOf ((P.seedSlice ρ).piecewise v T) b k K)
        =
      (P.seedSlice ρ).piecewise v (programFirst T f1 z (keysOf T b k K)) := by
  rw [keysOf_piecewise, programFirst_piecewise_seedSlice]

/-! ### The steps before the trigger -/

section Steps

/-- Flight 1 on side A: the refreshed core of flight 1 on the core. -/
theorem front1_refreshA (c : Core P) (v : P.Table) (ρ : P.Seed) :
    front1 (refreshA c v ρ) = ((front1 c).1, refreshA (front1 c).2 v ρ) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ₀, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases pr
  · rfl
  · simp only [front1, refreshA, ite_true, programFirst_keysOf_piecewise]

/-- Flight 1 on side B. -/
theorem front1_refreshB (c : Core P) (v : P.Table) (ρ : P.Seed) :
    front1 (refreshB c v ρ) = ((front1 c).1, refreshB (front1 c).2 v ρ) := rfl

/-- **The trigger**: the flight-3 activation makes the two sides equal. -/
theorem front3_refresh [Nonempty P.Table] (c : Core P) (v : P.Table) (ρ : P.Seed) (h : P.Flight2)
    (e : Option P.Packet) : front3 (refreshA c v ρ) h e = front3 (refreshB c v ρ) h e := rfl

/-- The party port's step, as `flatCore`. -/
def pstep (i : Fin 2) (x : BatchInput P) (c : Core P) : Option (OTOutput P.Output) × Core P :=
  if i = 0 then (none, c) else inputCore x c

/-- The party port keeps the phase. -/
theorem pstep_phase (i : Fin 2) (x : BatchInput P) (c : Core P) :
    (pstep i x c).2.phase = c.phase := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ₀, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold pstep
  split_ifs
  · rfl
  · rcases x with _ | _ | _ <;> cases σ <;> rfl

/-- The party port on side A. -/
theorem pstep_refreshA (i : Fin 2) (x : BatchInput P) (c : Core P) (v : P.Table) (ρ : P.Seed) :
    pstep i x (refreshA c v ρ) = ((pstep i x c).1, refreshA (pstep i x c).2 v ρ) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ₀, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold pstep
  split_ifs
  · rfl
  · rcases x with _ | _ | _ <;> cases σ <;> rfl

/-- The party port on side B. -/
theorem pstep_refreshB (i : Fin 2) (x : BatchInput P) (c : Core P) (v : P.Table) (ρ : P.Seed) :
    pstep i x (refreshB c v ρ) = ((pstep i x c).1, refreshB (pstep i x c).2 v ρ) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ₀, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold pstep
  split_ifs
  · rfl
  · rcases x with _ | _ | _ <;> cases σ <;> rfl

/-! #### The receiver's processing and the network steps, by phase -/

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)

theorem recvStep_start (c : Core P) (m : Flight P) (a : HAns P) (hph : c.phase = .start) :
    recvStep scfg kn c m a = pure (none, c) := by
  unfold recvStep
  rw [hph]

theorem recvStep_wait2_f2 (c : Core P) (h : P.Flight2) (a : HAns P) (hph : c.phase = .wait2) :
    recvStep scfg kn c (.f2 h) a = front3 c h a.1 := by
  unfold recvStep
  rw [hph]

theorem recvStep_wait2_ne (c : Core P) (m : Flight P) (a : HAns P) (hph : c.phase = .wait2)
    (hm : ∀ h, m ≠ .f2 h) : recvStep scfg kn c m a = pure (none, c) := by
  unfold recvStep
  rw [hph]
  cases m with
  | f2 h => exact absurd rfl (hm h)
  | _ => rfl

theorem netStepC_deliver_start (c : Core P) (a : HAns P) (hph : c.phase = .start) :
    netStepC scfg kn c (.deliver 1) a = pure (front1 c) := by
  simp only [netStepC, ite_true, hph]

theorem netStepC_deliver_some (c : Core P) (m : Flight P) (a : HAns P) (hph : c.phase = .wait2)
    (hs : c.sOut = some m) : netStepC scfg kn c (.deliver 1) a = recvStep scfg kn c m a := by
  simp only [netStepC, ite_true, hph, hs]

theorem netStepC_deliver_none (c : Core P) (a : HAns P) (hph : c.phase = .wait2)
    (hs : c.sOut = none) : netStepC scfg kn c (.deliver 1) a = pure (none, c) := by
  simp only [netStepC, ite_true, hph, hs]

theorem netStepC_deliver_ne (c : Core P) (i : Fin 2) (a : HAns P) (hi : i ≠ 1) :
    netStepC scfg kn c (.deliver i) a = pure (none, c) := by
  simp only [netStepC, hi, ite_false]

theorem netStepC_inject_ne (c : Core P) (i : Fin 2) (m : Flight P) (a : HAns P) (hi : i ≠ 0) :
    netStepC scfg kn c (.inject i m) a = pure (none, c) := by
  simp only [netStepC, hi, ite_false]

/-- Before the trigger, the receiver's processing of a flight is the same ignored step on both
sides, or the trigger. -/
theorem recvStep_refresh (c : Core P) (v : P.Table) (hph : c.phase = .start ∨ c.phase = .wait2)
    (m : Flight P) (a : HAns P) :
    (∀ ρ, recvStep scfg kn (refreshA c v ρ) m a = pure (none, refreshA c v ρ) ∧
        recvStep scfg kn (refreshB c v ρ) m a = pure (none, refreshB c v ρ)) ∨
      ∀ ρ, recvStep scfg kn (refreshA c v ρ) m a = recvStep scfg kn (refreshB c v ρ) m a := by
  rcases hph with hph | hph
  · exact Or.inl fun ρ => ⟨recvStep_start scfg kn _ m a hph, recvStep_start scfg kn _ m a hph⟩
  · by_cases hm : ∃ h, m = .f2 h
    · obtain ⟨h, rfl⟩ := hm
      refine Or.inr fun ρ => ?_
      rw [recvStep_wait2_f2 scfg kn (refreshA c v ρ) h a hph,
        recvStep_wait2_f2 scfg kn (refreshB c v ρ) h a hph]
      exact front3_refresh c v ρ h a.1
    · push Not at hm
      exact Or.inl fun ρ => ⟨recvStep_wait2_ne scfg kn _ m a hph hm,
        recvStep_wait2_ne scfg kn _ m a hph hm⟩

/-- **Before the trigger, a network step** is one deterministic step on both sides, with the same
reply and the relation kept, or it is the trigger, after which the two sides are equal. -/
theorem netStepC_refresh (c : Core P) (v : P.Table) (hph : c.phase = .start ∨ c.phase = .wait2)
    (q : NetQ P) (a : HAns P) :
    (∃ (r : NetR P) (c' : Core P), (c'.phase = .start ∨ c'.phase = .wait2) ∧
      ∀ ρ, netStepC scfg kn (refreshA c v ρ) q a = pure (r, refreshA c' v ρ) ∧
        netStepC scfg kn (refreshB c v ρ) q a = pure (r, refreshB c' v ρ)) ∨
      ∀ ρ, netStepC scfg kn (refreshA c v ρ) q a = netStepC scfg kn (refreshB c v ρ) q a := by
  rcases q with i | i | ⟨i, m⟩ | q
  · by_cases hi : i = 1
    · subst hi
      rcases hph with hst | hw
      · refine Or.inl ⟨(front1 c).1, (front1 c).2, Or.inr rfl, fun ρ => ⟨?_, ?_⟩⟩
        · rw [netStepC_deliver_start scfg kn (refreshA c v ρ) a hst, front1_refreshA]
        · rw [netStepC_deliver_start scfg kn (refreshB c v ρ) a hst, front1_refreshB]
      · cases hs : c.sOut with
        | none =>
          exact Or.inl ⟨none, c, Or.inr hw, fun ρ =>
            ⟨netStepC_deliver_none scfg kn _ a hw hs, netStepC_deliver_none scfg kn _ a hw hs⟩⟩
        | some m =>
          rcases recvStep_refresh scfg kn c v (Or.inr hw) m a with h | h
          · refine Or.inl ⟨none, c, Or.inr hw, fun ρ => ⟨?_, ?_⟩⟩
            · rw [netStepC_deliver_some scfg kn (refreshA c v ρ) m a hw hs]; exact (h ρ).1
            · rw [netStepC_deliver_some scfg kn (refreshB c v ρ) m a hw hs]; exact (h ρ).2
          · refine Or.inr fun ρ => ?_
            rw [netStepC_deliver_some scfg kn (refreshA c v ρ) m a hw hs,
              netStepC_deliver_some scfg kn (refreshB c v ρ) m a hw hs]
            exact h ρ
    · exact Or.inl ⟨none, c, hph, fun ρ =>
        ⟨netStepC_deliver_ne scfg kn _ i a hi, netStepC_deliver_ne scfg kn _ i a hi⟩⟩
  · exact Or.inl ⟨if i = 0 then c.sOut else c.out, c, hph, fun ρ => ⟨rfl, rfl⟩⟩
  · by_cases hi : i = 0
    · subst hi
      rcases recvStep_refresh scfg kn { c with sOut := some m } v hph m a with h | h
      · exact Or.inl ⟨none, { c with sOut := some m }, hph, fun ρ => ⟨(h ρ).1, (h ρ).2⟩⟩
      · exact Or.inr fun ρ => h ρ
    · exact Or.inl ⟨none, c, hph, fun ρ =>
        ⟨netStepC_inject_ne scfg kn _ i m a hi, netStepC_inject_ne scfg kn _ i m a hi⟩⟩
  · exact Or.inl ⟨none, c, hph, fun ρ => ⟨rfl, rfl⟩⟩

end Steps

/-! ### The handler coupling -/

section Coupling

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- A deterministic step with one reply that keeps the relation is coupled. -/
theorem coupled_of_pure {V R : Type} {q : ℕ}
    (YA YB : P.Seed → ProbOracleComp (ClosedPorts V) (R × (Core P × P.BindTable))) (r : R)
    (c : Core P) (v : P.Table) (Hb : P.BindTable) (hph : c.phase = .start ∨ c.phase = .wait2)
    (hA : ∀ ρ, YA ρ = pure (r, (refreshA c v ρ, Hb)))
    (hB : ∀ ρ, YB ρ = pure (r, (refreshB c v ρ, Hb))) :
    GatesCoupled 2 (HandlerCoupled.Post RefreshRel) q YA YB := by
  rw [show YA = fun ρ => pure (r, (refreshA c v ρ, Hb)) from funext hA,
    show YB = fun ρ => pure (r, (refreshB c v ρ, Hb)) from funext hB]
  exact .ret (fun ρ => (r, (refreshA c v ρ, Hb))) (fun ρ => (r, (refreshB c v ρ, Hb)))
    (Or.inl ⟨⟨r, fun _ => ⟨rfl, rfl⟩⟩, ⟨c, v, Hb, hph, fun _ => rfl, fun _ => rfl⟩⟩)

omit [Nonempty P.Seed] in
/-- A network activation before the trigger is coupled. -/
theorem coupled_net {V : Type} {k : ℕ} (kn : Knobs) (c : Core P) (v : P.Table) (Hb : P.BindTable)
    (hph : c.phase = .start ∨ c.phase = .wait2) (q : NetQ P)
    (YA YB : P.Seed → ProbOracleComp (ClosedPorts V)
      (RoutedNetR (OTOutput P.Output) (NetR P) × (Core P × P.BindTable)))
    (hA : ∀ ρ, YA ρ = (fun r => (Sum.inr r.1, (r.2, Hb))) <$>
      ProbOracleComp.sample (netStepC scfg kn (refreshA c v ρ) q (tableAns Hb (netCall c q))))
    (hB : ∀ ρ, YB ρ = (fun r => (Sum.inr r.1, (r.2, Hb))) <$>
      ProbOracleComp.sample (netStepC scfg kn (refreshB c v ρ) q (tableAns Hb (netCall c q)))) :
    GatesCoupled 2 (HandlerCoupled.Post RefreshRel) k YA YB := by
  rcases netStepC_refresh scfg kn c v hph q (tableAns Hb (netCall c q)) with ⟨r, c', hph', h⟩ | h
  · refine coupled_of_pure YA YB (Sum.inr r) c' v Hb hph' (fun ρ => ?_) (fun ρ => ?_)
    · rw [hA, (h ρ).1]; rfl
    · rw [hB, (h ρ).2]; rfl
  · exact .done (fun ρ => by rw [hA, hB, h ρ]) (HandlerCoupled.post_refl _)

/-- **The activations of `SFlat` are coupled along `RefreshRel`**, with energy constant `2` and cost
`1` per coherent main-table query. -/
theorem refresh_handlerCoupled (kn : Knobs) (cfg : HybCfg) :
    (SFlat P keyS scfg kn cfg).HandlerCoupled 2 RefreshRel (mainCost P) := by
  intro q sA sB hR
  obtain ⟨c, v, Hb, hph, hA, hB⟩ := id hR
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
    obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
    refine coupled_of_pure _ _ (pstep i x c).1 (pstep i x c).2 v Hb
      ((pstep_phase i x c).symm ▸ hph) (fun ρ => ?_) (fun ρ => ?_)
    · show pure ((pstep i x (refreshA c v ρ)).1, ((pstep i x (refreshA c v ρ)).2, Hb)) = _
      rw [pstep_refreshA]
    · show pure ((pstep i x (refreshB c v ρ)).1, ((pstep i x (refreshB c v ρ)).2, Hb)) = _
      rw [pstep_refreshB]
  · obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
    obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
    exact coupled_of_pure _ _ (Sum.inl none) c v Hb hph (fun _ => rfl) (fun _ => rfl)
  · rcases q with i | i | ⟨i, m⟩ | q
    · obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
      obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
      exact coupled_net scfg kn c v Hb hph (.deliver i) _ _ (fun _ => rfl) (fun _ => rfl)
    · obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
      obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
      exact coupled_net scfg kn c v Hb hph (.read i) _ _ (fun _ => rfl) (fun _ => rfl)
    · obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
      obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
      exact coupled_net scfg kn c v Hb hph (.inject i m) _ _ (fun _ => rfl) (fun _ => rfl)
    · cases q with
      | mainQuery => exact pilot_refresh_mainGate keyS scfg kn cfg sA sB hR
      | bindQuery =>
        obtain rfl : sA = fun ρ => (refreshA c v ρ, Hb) := funext hA
        obtain rfl : sB = fun ρ => (refreshB c v ρ, Hb) := funext hB
        exact .same Function.Embedding.inr (xorGate (bindFun P Hb))
          (fun ρ _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (refreshA c v ρ, Hb)))
          (fun ρ _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (refreshB c v ρ, Hb)))
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩,
            ⟨c, v, Hb, hph, fun _ => rfl, fun _ => rfl⟩⟩))

end Coupling

/-! ### The initial laws -/

section InitLaw

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)

/-- The law of `drawAll`, as nested draws. -/
theorem drawAll_eval : (drawAll P keyS).eval =
    (PMF.uniformOfFintype P.Table).bind fun T₀ => (PMF.uniformOfFintype P.Table).bind fun v =>
      (PMF.uniformOfFintype (FirstNonce P)).bind fun n =>
        (PMF.uniformOfFintype (P.Row → ZMod 2)).bind fun b => (samplePi keyS).eval.bind fun k =>
          (PMF.uniformOfFintype (P.Row → P.Key)).bind fun K =>
            (PMF.uniformOfFintype P.Seed).bind fun ρ =>
              (PMF.uniformOfFintype P.OutSeed).bind fun ab => PMF.pure ⟨T₀, v, n, b, k, K, ρ, ab⟩ :=
                  by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- **Resampling the seed** of the draws changes nothing. -/
theorem drawAll_bind_seed {γ : Type} (f : Draws P → PMF γ) :
    ((drawAll P keyS).eval.bind fun d =>
      (PMF.uniformOfFintype P.Seed).bind fun ρ => f { d with ρ := ρ }) =
      (drawAll P keyS).eval.bind f := by
  simp only [drawAll_eval, PMF.bind_bind, PMF.pure_bind]
  simp only [PMF.bind_comm (PMF.uniformOfFintype P.OutSeed) (PMF.uniformOfFintype P.Seed),
    PMF.bind_const]

/-- **The change of variables of the initial table**: for a test that does not read the fresh
slice, overwriting the seed slice of the initial table by the fresh slice changes nothing, since
for a fixed seed `(T₀, v) ↦ (seedSlice ρ).piecewise v T₀` maps two uniform tables to a uniform
table (`uniform_bind_piecewise`). -/
theorem drawAll_bind_piecewise {γ : Type} (f : Draws P → PMF γ)
    (hf : ∀ d w, f { d with v := w } = f d) :
    ((drawAll P keyS).eval.bind fun d =>
      f { d with T₀ := (P.seedSlice d.ρ).piecewise d.v d.T₀ }) =
      (drawAll P keyS).eval.bind f := by
  have hfg : f = fun d => f { d with v := d.T₀ } := funext fun d => (hf d d.T₀).symm
  rw [hfg]
  simp only [drawAll_eval, PMF.bind_bind, PMF.pure_bind]
  simp only [PMF.bind_comm _ (PMF.uniformOfFintype P.Seed)]
  congr 1
  funext ρ
  simp only [PMF.bind_const]
  exact uniform_bind_piecewise (P.seedSlice ρ) fun X =>
    (PMF.uniformOfFintype (FirstNonce P)).bind fun n =>
      (PMF.uniformOfFintype (P.Row → ZMod 2)).bind fun b => (samplePi keyS).eval.bind fun k =>
        (PMF.uniformOfFintype (P.Row → P.Key)).bind fun K =>
          (PMF.uniformOfFintype P.OutSeed).bind fun ab => f ⟨X, X, n, b, k, K, ρ, ab⟩

variable (scfg : SimConfig P)

/-- The initial law of `SFlat`: the packet hash, then the draws. -/
theorem SFlat_init_eval (kn : Knobs) (cfg : HybCfg) :
    (SFlat P keyS scfg kn cfg).init.eval = (PMF.uniformOfFintype P.BindTable).bind fun Hb =>
      (drawAll P keyS).eval.bind fun d => PMF.pure (coreOf cfg d, Hb) := by
  simp only [SFlat, initCore, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_map]
  rfl

variable (P) in
/-- The law of `x = (Hb, d)`: the packet hash and the draws (whose seed is drawn again). -/
noncomputable def drawLaw : PMF (P.BindTable × Draws P) :=
  (PMF.uniformOfFintype P.BindTable).bind fun Hb =>
    (drawAll P keyS).eval.bind fun d => PMF.pure (Hb, d)

/-- Side A's state (no refresh) at `x = (Hb, d)` and the seed `ρ`. -/
def stateA (cfg : HybCfg) (x : P.BindTable × Draws P) (ρ : P.Seed) : Core P × P.BindTable :=
  (refreshA (coreOf { cfg with refresh := false } x.2) x.2.v ρ, x.1)

/-- Side B's state (refresh) at `x = (Hb, d)` and the seed `ρ`. -/
def stateB (cfg : HybCfg) (x : P.BindTable × Draws P) (ρ : P.Seed) : Core P × P.BindTable :=
  (refreshB (coreOf { cfg with refresh := false } x.2) x.2.v ρ, x.1)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The initial states are related. -/
theorem refreshRel_state (cfg : HybCfg) (x : P.BindTable × Draws P) :
    RefreshRel (stateA cfg x) (stateB cfg x) :=
  ⟨coreOf { cfg with refresh := false } x.2, x.2.v, x.1, Or.inl rfl, fun _ => rfl, fun _ => rfl⟩

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- Side B's initial core is the core with refresh at the seed `ρ`. -/
theorem coreOf_refreshB (cfg : HybCfg) (hv : cfg.vLazy = false) (d : Draws P) (ρ : P.Seed) :
    refreshB (coreOf { cfg with refresh := false } d) d.v ρ =
      coreOf { cfg with refresh := true } { d with ρ := ρ } := by
  obtain ⟨prog, refresh, opp, vLazy, bLazy, back, consistent⟩ := cfg
  dsimp only at hv
  subst hv
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- Side A's initial core is the core without refresh at the seed `ρ`, on the initial table
whose seed slice is overwritten by the fresh slice. -/
theorem coreOf_refreshA (cfg : HybCfg) (d : Draws P) (ρ : P.Seed) :
    refreshA (coreOf { cfg with refresh := false } d) d.v ρ =
      coreOf { cfg with refresh := false }
        { d with ρ := ρ, T₀ := (P.seedSlice ρ).piecewise d.v d.T₀ } := by
  obtain ⟨prog, refresh, opp, vLazy, bLazy, back, consistent⟩ := cfg
  cases prog
  · simp only [refreshA, coreOf, programFirst_keysOf_piecewise, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- **Side B's initial law** draws `x`, then a uniform seed, and starts in `stateB x ρ`. -/
theorem SFlat_init_eval_B (kn : Knobs) (cfg : HybCfg) (hv : cfg.vLazy = false) :
    (SFlat P keyS scfg kn { cfg with refresh := true }).init.eval =
      (drawLaw P keyS).bind fun x => (PMF.uniformOfFintype P.Seed).map (stateB cfg x) := by
  rw [SFlat_init_eval]
  simp only [drawLaw, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def, stateB,
    coreOf_refreshB cfg hv]
  congr 1
  funext Hb
  exact (drawAll_bind_seed keyS fun d => PMF.pure (coreOf { cfg with refresh := true } d, Hb)).symm

/-- **Side A's initial law** draws `x`, then a uniform seed, and starts in `stateA x ρ`. -/
theorem SFlat_init_eval_A (kn : Knobs) (cfg : HybCfg) :
    (SFlat P keyS scfg kn { cfg with refresh := false }).init.eval =
      (drawLaw P keyS).bind fun x => (PMF.uniformOfFintype P.Seed).map (stateA cfg x) := by
  rw [SFlat_init_eval]
  simp only [drawLaw, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def, stateA,
    coreOf_refreshA]
  congr 1
  funext Hb
  exact (drawAll_bind_piecewise keyS (fun d => PMF.pure
      (coreOf { cfg with refresh := false } d, Hb))
    fun _ _ => rfl).symm.trans
      (drawAll_bind_seed keyS fun d => PMF.pure (coreOf { cfg with refresh := false }
        { d with T₀ := (P.seedSlice d.ρ).piecewise d.v d.T₀ }, Hb)).symm

end InitLaw

/-! ### The step -/

section Step

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The refresh step on the flat machines**: without and with the refresh, every program `Y`
whose coherent main-table queries cost at most `Qm` puts probabilities within `2 Qm / √|Seed|` on
every event. -/
theorem refresh_flat (kn : Knobs) (cfg : HybCfg) (hv : cfg.vLazy = false)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((SFlat P keyS scfg kn { cfg with refresh := false }).run Y ρ).toOuterMeasure S).toReal -
      (((SFlat P keyS scfg kn { cfg with refresh := true }).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.Seed) := by
  refine (QMachine.abs_sub_run_withInit_le (M := SFlat P keyS scfg kn { cfg with refresh := false })
    (refresh_handlerCoupled keyS scfg kn _) (by norm_num) Y hQ (drawLaw P keyS) (stateA cfg)
    (stateB cfg) (refreshRel_state cfg) _ _ (SFlat_init_eval_A keyS scfg kn cfg)
    (SFlat_init_eval_B keyS scfg kn cfg hv) ρ S).trans (le_of_eq ?_)
  ring

/-- **Steps 2 and 10, the general lemma**: two hybrids that differ only in `refresh`, with the
fresh slice drawn at `init` (`vLazy = false`), composed with the plain packet hash, give every
program `Y` on the routed interface, from every state of its wires, probabilities within
`2 Qm / √|Seed|` on every event, where `Qm` bounds the coherent main-table queries of `Y`. The
statement is symmetric: `b₁`, `b₂` are any two values of `refresh`. -/
theorem refresh_step (cfg : HybCfg) (hv : cfg.vLazy = false) (b₁ b₂ : Bool)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SOuter P keyS scfg { cfg with refresh := b₁ }).comp (hashTable P)).run Y ρ).toOuterMeasure
        S).toReal -
      ((((SOuter P keyS scfg { cfg with refresh := b₂ }).comp (hashTable P)).run Y ρ).toOuterMeasure
        S).toReal| ≤ 2 * Qm / √(Fintype.card P.Seed) := by
  rw [SOuter_comp_hashTable_run, SOuter_comp_hashTable_run]
  have h := refresh_flat keyS scfg cfg.knobs cfg hv Y hQ ρ S
  have h0 : (0 : ℝ) ≤ 2 * Qm / √(Fintype.card P.Seed) := by positivity
  cases b₁ <;> cases b₂
  · simpa using h0
  · exact h
  · rw [abs_sub_comm]; exact h
  · simpa using h0

/-- **Step 2** (`h1` → `h2`): the refresh of the seed slice at flight 3 is switched on. -/
theorem step2S (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SOuter P keyS scfg HybCfg.h1).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal -
      ((((SOuter P keyS scfg HybCfg.h2).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.Seed) :=
  refresh_step keyS scfg HybCfg.h2 rfl false true Y hQ ρ S

/-- **Step 10** (`h9E` → `h10`): the refresh is switched off again. -/
theorem step10S (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SOuter P keyS scfg HybCfg.h9E).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal -
      ((((SOuter P keyS scfg HybCfg.h10).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.Seed) :=
  refresh_step keyS scfg HybCfg.h10 rfl true false Y hQ ρ S

/-! ### In the shape of `SenderCase` -/

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)

/-- **Steps 2 and 10 with the adversary in front**: the composite of `SenderCase`, with the count
hypothesis of `SenderCase` on the environment's program linked against the lifted adversary. -/
theorem refresh_step_exec (cfg : HybCfg) (hv : cfg.vLazy = false) (b₁ b₂ : Bool)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qm : ℕ}
    (hQm : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg { cfg with refresh := b₁ }).comp (hashTable P))).run Z
          ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg { cfg with refresh := b₂ }).comp (hashTable P))).run Z
          ρ).toOuterMeasure S).toReal| ≤ 2 * Qm / √(Fintype.card P.Seed) := by
  rw [QMachine.run_comp _ ((SOuter P keyS scfg { cfg with refresh := b₁ }).comp (hashTable P)),
    QMachine.run_comp _ ((SOuter P keyS scfg { cfg with refresh := b₂ }).comp (hashTable P))]
  exact refresh_step keyS scfg cfg hv b₁ b₂ _ hQm (zeroExtend ρ (Wires.card (A.Reg κ))) S

/-- **Step 2 with the adversary in front.** -/
theorem step2S_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qm : ℕ}
    (hQm : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h1).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h2).comp (hashTable P))).run Z ρ).toOuterMeasure
          S).toReal| ≤ 2 * Qm / √(Fintype.card P.Seed) :=
  refresh_step_exec keyS scfg A κ HybCfg.h2 rfl false true Z ρ S hQm

/-- **Step 10 with the adversary in front.** -/
theorem step10S_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qm : ℕ}
    (hQm : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h9E).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h10).comp (hashTable P))).run Z ρ).toOuterMeasure
          S).toReal| ≤ 2 * Qm / √(Fintype.card P.Seed) :=
  refresh_step_exec keyS scfg A κ HybCfg.h10 rfl true false Z ρ S hQm

end Step

end EchoOT.BatchOTq.Sender.Refresh
