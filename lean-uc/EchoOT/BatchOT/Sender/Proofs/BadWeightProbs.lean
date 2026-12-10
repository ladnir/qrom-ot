module

public import EchoOT.BatchOT.Sender.Proofs.BadWeightEvents

/-!
# The statistical lemmas of step 6: the three events over the fresh values

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Proofs/BadWeight.lean` (see
`output/sender/vendored-s1f.md`): from the section `Events`, `labels_eq_eff`, `checksPass_iff`
and `step6Mark_cases` (the events themselves are in `BadWeightEvents.lean`); the section
`Probabilities` in full (`expect_resample`, `viewAt_refresh`, `zeroAt_prob`, `sepAt_prob`,
`rankAt_prob` and their helpers); `expect_le_of_forall_le`; `rankBound_nonneg`; and
`simAccept_eq` from the section `Step6`. Everything built on `ClientPre`, `Stage` or the
extractor's `Joint` is dropped. Statements and proofs unchanged; this docstring replaces the
source's.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators


/-- An average of values at most `c ≥ 0` is at most `c` (also over an empty type). -/
theorem expect_le_of_forall_le {Y : Type*} [Fintype Y] {f : Y → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, f y ≤ c) : 𝔼 y, f y ≤ c := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [Finset.univ_eq_empty, hc]
  · exact Finset.expect_le Finset.univ_nonempty fun y _ => h y


section Events

variable {P : Params}

/-- The honest receiver's labels are the effective labels of its raw choice. -/
theorem labels_eq_eff (T : P.Table) (s : SimCoins P) (L : P.Packet) :
    Receiver.labels T s.recv s.ρ L =
      eff (zeroLabel (T.viewAt L.1 s.ρ) s.coins L) (diff (T.viewAt L.1 s.ρ) s.coins L) s.b := by
  funext i
  rcases zmod2_cases (s.b i) with h | h
  · simp [Receiver.labels, eff, zeroLabel, diff, branchLabel, SimCoins.recv, SimCoins.coins,
      Params.Table.viewAt, Params.Table.gamma, h]
  · simp [Receiver.labels, eff, zeroLabel, diff, branchLabel, SimCoins.recv, SimCoins.coins,
      Params.Table.viewAt, Params.Table.gamma, h]

/-- The honest tag checks are `Passes` at the receiver's raw choice. -/
theorem checksPass_iff (T : P.Table) (s : SimCoins P) (f4 : P.Flight4) :
    Receiver.checksPass T s.recv s.ρ f4 = true ↔
      Passes P.π (P.column (T.viewAt f4.1.1 s.ρ).checkVal) (T.viewAt f4.1.1 s.ρ).bit f4.2
        (zeroLabel (T.viewAt f4.1.1 s.ρ) s.coins f4.1) (diff (T.viewAt f4.1.1 s.ρ) s.coins f4.1)
        s.b := by
  have h := labels_eq_eff T s f4.1
  unfold Receiver.checksPass
  rw [decide_eq_true_iff, h]
  rfl

/-- The step-6 mark lies in the union of the three events. -/
theorem step6Mark_cases (Tl : P.Table) (s : SimCoins P) (e : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb)
    (h : step6Mark P Tl s e m2 m4 y) :
    ZeroAt Tl s.ρ s.coins e ∨ SepAt Tl s.ρ s.coins e ∨ RankAt Tl s.ρ s.coins s.b s.ab m4 := by
  obtain ⟨h1, h2⟩ := h
  rcases m2 with _ | d
  · simp [honestState] at h1
  rcases m4 with _ | f4
  · simp [honestState] at h1
  simp only [honestState] at h1
  split_ifs at h1 with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hc
    obtain ⟨⟨⟨-, -⟩, hpass⟩, he⟩ := hc
    subst he
    by_cases hz : ZeroEv (Tl.viewAt f4.1.1 s.ρ) s.coins f4.1
    · exact Or.inl ⟨f4.1, rfl, hz⟩
    by_cases hs : SepEv (Tl.viewAt f4.1.1 s.ρ) s.coins f4.1
    · exact Or.inr (Or.inl ⟨f4.1, rfl, hs⟩)
    refine Or.inr (Or.inr ⟨f4, rfl, hz, hs, (checksPass_iff Tl s f4).1 hpass, ?_⟩)
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 hz
    · exact absurd h2 hs
    · exact h2
  · simp at h1

end Events

/-! ### The probabilities of the three events over the fresh values -/

section Probabilities

theorem ite_one_zero_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Resampling.** If `Φ x a` overwrites part of `a` by `x` and `r` reads that part back,
with `Φ (r a) (Φ x a) = a`, then a uniform `a` and an independent uniform `x` give a uniform
`Φ x a`. -/
theorem expect_resample {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (Φ : B → A → A)
    (r : A → B) (h1 : ∀ x a, r (Φ x a) = x) (h2 : ∀ x a, Φ (r a) (Φ x a) = a) (H : A → ℝ) :
    𝔼 a, H a = 𝔼 a, 𝔼 x, H (Φ x a) := by
  let e : B × A ≃ B × A :=
    { toFun := fun p => (r p.2, Φ p.1 p.2)
      invFun := fun p => (r p.2, Φ p.1 p.2)
      left_inv := fun p => Prod.ext (by simp [h1]) (by simp [h2])
      right_inv := fun p => Prod.ext (by simp [h1]) (by simp [h2]) }
  have h : 𝔼 x, 𝔼 a, H (Φ x a) = 𝔼 x : B, 𝔼 a : A, H a := by
    rw [← Finset.expect_product' (f := fun x a => H (Φ x a)),
      ← Finset.expect_product' (f := fun (_ : B) a => H a), Finset.univ_product_univ]
    exact Fintype.expect_equiv e _ _ fun _ => rfl
  rw [Fintype.expect_const] at h
  rw [← h, Finset.expect_comm]

variable {P : Params}

/-- The view at `ρ` after the slice refresh reads the fresh table `v` (and the shared setup of
the frame). -/
theorem viewAt_refresh (T1 v : P.Table) (η : P.Salt) (ρ : P.Seed) :
    Params.Table.viewAt ((P.seedSlice ρ).piecewise v T1) η ρ =
      (⟨T1.shared, v ⟨.checkExp, ρ⟩, v ⟨.tweakExp, ρ⟩, fun j a x => v ⟨.bit, (η, ρ, j, a, x)⟩⟩ :
        View P) := by
  have hin : ∀ a ∈ P.seedSlice ρ, (P.seedSlice ρ).piecewise v T1 a = v a :=
    fun a ha => Finset.piecewise_eq_of_mem _ _ _ ha
  simp only [Params.Table.viewAt, Params.Table.shared, Params.Table.checkExp,
    Params.Table.tweakExp]
  congr 1
  · exact Finset.piecewise_eq_of_notMem _ _ _
      (fun h => Option.some_ne_none ρ (Finset.mem_filter.1 h).2.symm)
  · exact hin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  · exact hin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  · funext j a x
    exact hin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

theorem diff_eq_add_tweak (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet)
    (i : P.Row) :
    diff V k L i = (P.dec V.shared (P.secret (k i 1)) (L.2.2.2 i) 1 (P.offset L.2.1 L.2.2.1 1) -
      P.dec V.shared (P.secret (k i 0)) (L.2.2.2 i) 0 (P.offset L.2.1 L.2.2.1 0)) +
      P.tweak V.tweakVal := by
  simp only [diff, branchLabel, one_smul, zero_smul, add_zero]
  abel

theorem zeroBound_nonneg {pz : ℝ} (hz : ZeroBound P pz) : 0 ≤ pz :=
  (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num).trans (hz 0)

theorem sepBound_nonneg {ps : ℝ} (hs : SepBound P ps) : 0 ≤ ps :=
  (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
    split_ifs <;> norm_num).trans (hs 0 0)

open Classical in
/-- Over the fresh table, the zero-difference event at a fixed extracted packet has
probability at most `pz`. -/
theorem zeroAt_prob {pz : ℝ} (hz : ZeroBound P pz) (T1 : P.Table) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet) :
    (𝔼 v : P.Table, if ZeroAt ((P.seedSlice ρ).piecewise v T1) ρ k e then (1 : ℝ) else 0) ≤
      pz := by
  have hpz := zeroBound_nonneg hz
  rcases e with _ | L
  · simp [ZeroAt, hpz]
  rcases isEmpty_or_nonempty P.Table with hT | hne
  · simp [Finset.univ_eq_empty, hpz]
  obtain ⟨v0⟩ := hne
  have : Nonempty P.TweakVal := ⟨v0 ⟨.tweakExp, ρ⟩⟩
  rw [expect_resample (A := P.Table) (B := P.TweakVal)
    (fun x v => Function.update v ⟨.tweakExp, ρ⟩ x) (fun v => v ⟨.tweakExp, ρ⟩)
    (fun x v => Function.update_self _ _ _)
    (fun x v => by simp only [Function.update_idem, Function.update_eq_self])]
  refine expect_le_of_forall_le hpz fun v => le_trans (Finset.expect_le_expect fun x _ =>
    ite_one_zero_mono ?_) (hz fun i =>
      P.dec T1.shared (P.secret (k i 1)) (L.2.2.2 i) 1 (P.offset L.2.1 L.2.2.1 1) -
        P.dec T1.shared (P.secret (k i 0)) (L.2.2.2 i) 0 (P.offset L.2.1 L.2.2.1 0))
  rintro ⟨L', hL', i, hi⟩
  cases hL'
  refine ⟨i, ?_⟩
  rw [diff_eq_add_tweak, viewAt_refresh] at hi
  simpa using hi

/-- Overwrite the check expansion at `ρ` and the bit tags at `(η, ρ)` of a table. -/
def glueSep (η : P.Salt) (ρ : P.Seed)
    (cg : P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2)) (v : P.Table) : P.Table
  | ⟨.checkExp, ρ'⟩ => if ρ' = ρ then cg.1 else v ⟨.checkExp, ρ'⟩
  | ⟨.bit, (η', ρ', j, a, x)⟩ => if η' = η ∧ ρ' = ρ then cg.2 j a x else v ⟨.bit, (η', ρ', j, a, x)⟩
  | a => v a

/-- Read the check expansion at `ρ` and the bit tags at `(η, ρ)` of a table. -/
def readSep (η : P.Salt) (ρ : P.Seed) (v : P.Table) :
    P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2) :=
  (v ⟨.checkExp, ρ⟩, fun j a x => v ⟨.bit, (η, ρ, j, a, x)⟩)

theorem readSep_glueSep (η : P.Salt) (ρ : P.Seed)
    (cg : P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2)) (v : P.Table) :
    readSep η ρ (glueSep η ρ cg v) = cg := by
  simp [readSep, glueSep]

theorem glueSep_readSep (η : P.Salt) (ρ : P.Seed)
    (cg : P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2)) (v : P.Table) :
    glueSep η ρ (readSep η ρ v) (glueSep η ρ cg v) = v := by
  funext ⟨d, x⟩
  cases d with
  | checkExp =>
    by_cases h : x = ρ
    · subst h; simp [glueSep, readSep]
    · simp [glueSep, h]
  | bit =>
    obtain ⟨η', ρ', j, a, x'⟩ := x
    by_cases h : η' = η ∧ ρ' = ρ
    · obtain ⟨rfl, rfl⟩ := h
      simp [glueSep, readSep]
    · simp only [glueSep, h, ↓reduceIte]
  | _ => rfl

theorem glueSep_check (η : P.Salt) (ρ : P.Seed)
    (cg : P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2)) (v : P.Table) :
    glueSep η ρ cg v ⟨.checkExp, ρ⟩ = cg.1 := by
  simp [glueSep]

theorem glueSep_bit (η : P.Salt) (ρ : P.Seed)
    (cg : P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2)) (v : P.Table) (j : P.Check)
    (a : ZMod 2) (x : P.L) :
    glueSep η ρ cg v ⟨.bit, (η, ρ, j, a, x)⟩ = cg.2 j a x := by
  simp [glueSep]

open Classical in
/-- Over the fresh table, the separation event at a fixed extracted packet has probability at
most `ps`. -/
theorem sepAt_prob {ps : ℝ} (hs : SepBound P ps) (T1 : P.Table) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet) :
    (𝔼 v : P.Table, if SepAt ((P.seedSlice ρ).piecewise v T1) ρ k e then (1 : ℝ) else 0) ≤
      ps := by
  have hps := sepBound_nonneg hs
  rcases e with _ | L
  · simp [SepAt, hps]
  rcases isEmpty_or_nonempty P.Table with hT | hne
  · simp [Finset.univ_eq_empty, hps]
  obtain ⟨v0⟩ := hne
  have : Nonempty P.CheckVal := ⟨v0 ⟨.checkExp, ρ⟩⟩
  rw [expect_resample (A := P.Table) (B := P.CheckVal × (P.Check → ZMod 2 → P.L → ZMod 2))
    (glueSep L.1 ρ) (readSep L.1 ρ) (readSep_glueSep L.1 ρ) (glueSep_readSep L.1 ρ)]
  refine expect_le_of_forall_le hps fun v => ?_
  let V0 : View P := ⟨T1.shared, v0 ⟨.checkExp, ρ⟩, v ⟨.tweakExp, ρ⟩, fun _ _ _ => 0⟩
  refine le_trans (Finset.expect_le_expect fun cg _ => ite_one_zero_mono
    (q := ∃ b b', NeedsSeparation P.π (diff V0 k L) b b' ∧
      ¬ Separated P.π (P.column cg.1) cg.2 (zeroLabel V0 k L) (diff V0 k L) b b') ?_) ?_
  · rintro ⟨L', hL', hsep⟩
    cases hL'
    rw [viewAt_refresh] at hsep
    simp only [glueSep_check, glueSep_bit] at hsep
    exact hsep
  · rw [← Finset.univ_product_univ, Finset.expect_product' (f := fun cv g =>
      if ∃ b b', NeedsSeparation P.π (diff V0 k L) b b' ∧
        ¬ Separated P.π (P.column cv) g (zeroLabel V0 k L) (diff V0 k L) b b'
      then (1 : ℝ) else 0)]
    exact hs _ _

theorem expect_expect_eq_prod {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    𝔼 a, 𝔼 b, f a b = 𝔼 p : A × B, f p.1 p.2 := by
  rw [← Finset.univ_product_univ, Finset.expect_product']

open Classical in
/-- Over the receiver's raw choice and output-map seed, acceptance with rank failure at a fixed
flight 4, with no zero difference and every needed pair separated, has probability at most
`pr`. -/
theorem rankAt_prob {pr : ℝ} (hpr : 0 ≤ pr) (hr : RankBound P pr) (Tl : P.Table) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (m4 : Option P.Flight4) :
    (𝔼 y : (P.Row → ZMod 2) × P.OutSeed, if RankAt Tl ρ k y.1 y.2 m4 then (1 : ℝ) else 0) ≤
      pr := by
  rw [← expect_expect_eq_prod (fun b ab => if RankAt Tl ρ k b ab m4 then (1 : ℝ) else 0)]
  rcases m4 with _ | f4
  · simp [RankAt, hpr]
  by_cases hz : ZeroEv (Tl.viewAt f4.1.1 ρ) k f4.1
  · simp [RankAt, hz, hpr]
  by_cases hs : SepEv (Tl.viewAt f4.1.1 ρ) k f4.1
  · simp [RankAt, hs, hpr]
  set V := Tl.viewAt f4.1.1 ρ with hV
  have hsep : ∀ b b', NeedsSeparation P.π (diff V k f4.1) b b' →
      Separated P.π (P.column V.checkVal) V.bit (zeroLabel V k f4.1) (diff V k f4.1) b b' :=
    fun b b' hn => by
      by_contra hns
      exact hs ⟨b, b', hn, hns⟩
  have key := hr (zeroLabel V k f4.1) (diff V k f4.1) (P.column V.checkVal) V.bit f4.2
    (fun i hi => hz ⟨i, hi⟩) hsep
  refine le_trans (Finset.expect_le_expect fun b _ => Finset.expect_le_expect fun ab _ =>
    ite_one_zero_mono ?_) key
  rintro ⟨f4', hf4, -, -, h⟩
  cases hf4
  exact h

end Probabilities

section NonNeg

variable {P : Params}

/-- `RankBound` forces `0 ≤ pr` as soon as some label is odd: a constant odd difference makes
its premises hold (nothing needs separation). -/
theorem rankBound_nonneg {pr : ℝ} (hr : RankBound P pr) (hodd : ∃ x : P.L, P.π x = 1) :
    0 ≤ pr := by
  classical
  obtain ⟨x, hx⟩ := hodd
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact zero_ne_one hx
  refine (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ?_).trans
    (hr (fun _ => 0) (fun _ => x) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ => hx0) fun b b' hn => ?_)
  · split_ifs <;> norm_num
  · exfalso
    obtain ⟨z, hz, hz0, hπ⟩ := hn
    have hz' : z ∈ Submodule.span (ZMod 2) {x} :=
      Submodule.span_mono (by rintro _ ⟨i, -, rfl⟩; rfl) hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
    rcases zmod2_cases c with rfl | rfl
    · exact hz0 (zero_smul _ _)
    · rw [one_smul, hx] at hπ
      exact one_ne_zero hπ


end NonNeg

section Step6

variable {P : Params}

/-- The simulator's consistent acceptance is the honest consistent receiver's
(`passes` on `T.viewAt` is `Receiver.checksPass`). -/
theorem simAccept_eq (T : P.Table) (s : SimCoins P) (e : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb) :
    simAccept T s true e m2 m4 y = (honestState T s.recv true e m2 m4 y).isSome := by
  rcases m2 with _ | d <;> rcases m4 with _ | f4
  · rfl
  · rfl
  · rfl
  · have hp : passes (T.viewAt f4.1.1 s.ρ) s.coins f4 s.b = Receiver.checksPass T s.recv s.ρ f4 :=
      rfl
    simp only [simAccept, honestState, hp]
    split_ifs with hc
    · exact hc
    · exact Bool.eq_false_iff.2 hc


end Step6

end EchoOT.BatchOT.CorruptSender.Proofs
