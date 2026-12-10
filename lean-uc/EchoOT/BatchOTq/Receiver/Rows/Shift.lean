module

public import EchoOT.BatchOTq.Receiver.Rows.Worlds

/-!
# Step 4: the substitution `rᵢ ↦ rᵢ + (h + 1) Δ` (exact)

In the middle world `Wmid P encS H R i` the tail of row `i` at the branch `h = hstar H T f1 i` is
replaced by a uniform value, so the replaced ciphertext depends on the label of branch `h + 1`
only (`RowHiding.replace_label`). For `i ∉ R` that label is `rᵢ + (h + 1)(Δ + Γ)`; in
`Wmid P encS H (insert i R) i` it is `rᵢ + (h + 1) Γ`. Drawing `rᵢ + (h + 1) Δ` in place of `rᵢ`
turns the second into the first. The tags and flight 6 read `r` only through
`λ_v(z) = z + (v + π z) Δ`, which does not change when `z` moves by a multiple of `Δ`
(`lam_add_smul`, `mix_add_single`, copied from the old `Receiver/Proofs/Exact.lean`).

`shift_step`: for `i ∉ R`, `Wmid P encS H (insert i R) i` and `Wmid P encS H R i` give every
program the same law. Proof by `row_run_eq` with the deterministic kernel `shiftS` (shift `rᵢ` by
`(h + 1) Δ` after flight 4, reading flight 1 and `Δ` from the phase); no invariant is needed.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability EchoOT.BatchOTq.Receiver.Bind

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### Copied from `lean/EchoOT/BatchOT/Receiver/Proofs/Exact.lean` (model-free) -/

/-- `lam` only depends on the pair `{z, z + Δ}`. Copied unchanged from `lam_add_smul` in
`lean/EchoOT/BatchOT/Receiver/Proofs/Exact.lean`. -/
theorem lam_add_smul {Δ : P.L} (hΔ : P.π Δ = 1) (v : ZMod 2) (z : P.L) (c : ZMod 2) :
    lam P.π Δ v (z + c • Δ) = lam P.π Δ v z := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp only [lam, one_smul, map_add, hΔ]
    rw [show v + (P.π z + 1) = (v + P.π z) + 1 by ring, add_smul, one_smul]
    calc z + Δ + ((v + P.π z) • Δ + Δ) = z + (v + P.π z) • Δ + (Δ + Δ) := by abel
      _ = z + (v + P.π z) • Δ := by rw [add_self_eq_zero_of_zmod2, add_zero]

/-- Copied unchanged from `mix_add_single` in `lean/EchoOT/BatchOT/Receiver/Proofs/Exact.lean`. -/
theorem mix_add_single (a : P.Row → ZMod 2) (r : P.Row → P.L) (i : P.Row) (d : P.L) :
    mix a (r + Pi.single i d) = mix a r + a i • d := by
  simp only [mix, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-! ### The tags and flight 6 under the shift -/

/-- The shift of `r`: `(h + 1) Δ` at row `i`, with `h = hstar H T f1 i`. -/
noncomputable def shiftD (H : RowHiding P) (i : P.Row) (T : P.Table) (f1 : P.Flight1) (Δ : P.L) :
    P.Row → P.L :=
  Pi.single i ((hstar H T f1 i + 1) • Δ)

theorem tags_shift (T : P.Table) (c : SendCoins P) (ρ : P.Seed) (i : P.Row) (b : ZMod 2)
    (hΔ : P.π (Sender.delta T c ρ) = 1) :
    Sender.tags T { c with r := c.r + Pi.single i (b • Sender.delta T c ρ) } ρ =
      Sender.tags T c ρ := by
  funext j v
  simp only [Sender.tags]
  rw [mix_add_single, smul_smul]
  exact congrArg _ (lam_add_smul hΔ v _ _)

theorem flight6_shift (T : P.Table) (c : SendCoins P) (msgs : P.Pairs) (f4 : P.Flight4)
    (Δ : P.L) (hΔ : P.π Δ = 1) (i : P.Row) (b : ZMod 2) (m5 : Option P.Flight5) :
    Sender.flight6 T { c with r := c.r + Pi.single i (b • Δ) } msgs (some (f4, Δ)) m5 =
      Sender.flight6 T c msgs (some (f4, Δ)) m5 := by
  cases m5 with
  | none => rfl
  | some f5 =>
    simp only [Sender.flight6, mix_add_single, smul_smul]
    congr 2
    funext j h
    rw [lam_add_smul hΔ]

/-! ### The kernel -/

/-- **The kernel**: after flight 4, shift `rᵢ` by `(h + 1) Δ`, with flight 1 and `Δ` read from the
phase. -/
noncomputable def shiftS (H : RowHiding P) (i : P.Row) (s : RState P) : RState P :=
  match s.phase with
  | .wait5 f1 _ Δ => { s with coins := { s.coins with r := s.coins.r + shiftD H i s.T f1 Δ.1 } }
  | .done f1 Δ => { s with coins := { s.coins with r := s.coins.r + shiftD H i s.T f1 Δ.1 } }
  | _ => s

variable (H : RowHiding P) (i : P.Row)

theorem shift_frame (s : RState P) :
    (shiftS H i s).rOut = s.rOut ∧ (shiftS H i s).out = s.out ∧ (shiftS H i s).T = s.T ∧
      (shiftS H i s).Hb = s.Hb ∧ (shiftS H i s).phase = s.phase := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shift_set (s : RState P) (r : Option (Flight P)) :
    shiftS H i { s with rOut := r } = { shiftS H i s with rOut := r } := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> rfl

theorem shift_input (j : Fin 2) (x : BatchInput P) (s : RState P) :
    rInput j x (shiftS H i s) = ((rInput j x s).1, shiftS H i (rInput j x s).2) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  by_cases hj : j = 0
  · subst hj
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [rInput, hj]

/-- Outside flight 4, the honest step commutes with the shift. -/
theorem shift_step_honest (s : RState P) (m : Flight P)
    (hm : ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ) :
    rStep (shiftS H i s) m = ((rStep s m).1, shiftS H i (rStep s m).2) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => cases m <;> rfl
  | wait3 f1 =>
    cases m with
    | f3 ρ => exact absurd rfl (hm f1 ρ rfl)
    | _ => rfl
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        have h6 := flight6_shift T c msgs f4 Δ.1 Δ.2 i (hstar H T f1 i + 1) (some f5)
        rcases h6' : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6
        · simp only [rStep, rSendC, shiftS, rOnF5, shiftD] at h6 ⊢
          rw [h6, h6']
        · simp only [rStep, rSendC, shiftS, rOnF5, shiftD] at h6 ⊢
          rw [h6, h6']
    | _ => rfl
  | done f1 Δ => cases m <;> rfl

/-- Flight 4 with shifted coins is flight 4 followed by the shift, if the packets agree. -/
theorem post4_shift (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) (c : SendCoins P)
    (L : P.Packet) :
    rPost4 s f1 ρ { c with r := c.r + shiftD H i s.T f1 (Sender.delta s.T c ρ) } L =
      ((rPost4 s f1 ρ c L).1, shiftS H i (rPost4 s f1 ρ c L).2) := by
  have hΔ : P.π (Sender.delta s.T c ρ) = 1 := tweak_odd c.Δ₀ s.T ρ
  simp only [rPost4, shiftD]
  rw [tags_shift s.T c ρ i _ hΔ]
  rfl

/-- **The replaced row under the shift.** For `i ∉ R`, the middle ciphertexts of `insert i R` at
`r + (h + 1)(Δ₀ + Γ)` at row `i` are those of `R` at `r`. -/
theorem midRow_shift (R : Finset P.Row) (hi : i ∉ R) (T : P.Table) (f1 : P.Flight1) (Δ₀ Γ : P.L)
    (r : P.Row → P.L) (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) (v : H.Tail) :
    Function.update (rowsCt (insert i R) T f1 Δ₀ Γ (r + shiftD H i T f1 (Δ₀ + Γ)) D₀ D₁ enc) i
        (H.replaceTail (hstar H T f1 i)
          (rowsCt (insert i R) T f1 Δ₀ Γ (r + shiftD H i T f1 (Δ₀ + Γ)) D₀ D₁ enc i) v) =
      Function.update (rowsCt R T f1 Δ₀ Γ r D₀ D₁ enc) i
        (H.replaceTail (hstar H T f1 i) (rowsCt R T f1 Δ₀ Γ r D₀ D₁ enc i) v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, rowsCt]
    refine H.replace_label _ _ _ _ _ _ _ _ _ ?_
    simp only [rowLabels, Finset.mem_insert_self, ite_true, hi, ite_false, shiftD, Pi.add_apply,
      Pi.single_eq_same, smul_add]
    rw [add_assoc, add_assoc, add_self_eq_zero_of_zmod2, add_zero]
  · have hl : rowLabels (insert i R) Δ₀ Γ (r + shiftD H i T f1 (Δ₀ + Γ)) j = rowLabels R Δ₀ Γ r j :=
      by
      funext a
      simp only [rowLabels, Finset.mem_insert, hj, false_or, shiftD, Pi.add_apply,
        Pi.single_eq_of_ne hj, add_zero]
    simp only [Function.update_of_ne hj, rowsCt, hl]

section Step

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

omit [Nonempty P.Table] [Nonempty { Δ // P.π Δ = 1 }] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- Flight 4 of the middle worlds, under the shift. -/
theorem f4_shift (R : Finset P.Row) (hi : i ∉ R) (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) :
    (lazyF4 (encDflt encS) (midCts encS H (insert i R) i) s f1 ρ).eval =
      (lazyF4 (encDflt encS) (midCts encS H R i) s f1 ρ).eval.map
        fun x => (x.1, shiftS H i x.2) := by
  set d := shiftD H i s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ + s.T.gamma ρ) with hd
  simp only [lazyF4, midCts, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  rw [← unif_bind_equiv (Equiv.addRight d)]
  refine congrArg _ (funext fun r => congrArg _ (funext fun D₀ => congrArg _ (funext fun D₁ =>
    congrArg _ (funext fun enc => congrArg _ (funext fun v => ?_)))))
  rw [Equiv.coe_addRight]
  have hrow := midRow_shift H i R hi s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁
    enc v
  have hpost := post4_shift H i s f1 ρ (lazyCoins (encDflt encS) s ρ r D₀ D₁)
    (s.coins.η, D₀, D₁, Function.update
      (rowsCt R s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ enc) i
      (H.replaceTail (hstar H s.T f1 i)
        (rowsCt R s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ enc i) v))
  rw [← hpost, ← hrow]
  rfl

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem hsend_shift (R : Finset P.Row) (hi : i ∉ R) (s : RState P) (m : Flight P) :
    ((PMF.pure ()).bind fun _ =>
      (rSendWith (lazyF4 (encDflt encS) (midCts encS H (insert i R) i)) (shiftS H i s) m).eval) =
      (rSendWith (lazyF4 (encDflt encS) (midCts encS H R i)) s m).eval.bind fun x =>
        (PMF.pure ()).map fun _ => (x.1, shiftS H i x.2) := by
  rcases f4_or s m with ⟨f1, ρ, hph, rfl⟩ | hm
  · have hs : shiftS H i s = s := by
      obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
      subst hph
      rfl
    rw [hs, PMF.pure_bind, rSendWith_f4 _ s f1 ρ hph, rSendWith_f4 _ s f1 ρ hph,
      f4_shift H i encS R hi s f1 ρ]
    simp only [PMF.pure_map]
    rfl
  · have hm' : ∀ f1 ρ, (shiftS H i s).phase = .wait3 f1 → m ≠ .f3 ρ := fun f1 ρ h =>
      hm f1 ρ ((shift_frame H i s).2.2.2.2.symm.trans h)
    refine hsend_pure (PMF.pure ()) (fun s _ => shiftS H i s) _ _ s m (rStep s m).1 (rStep s m).2
      (rSendWith_step _ s m hm) (fun _ => ?_)
    rw [rSendWith_step _ _ m hm', shift_step_honest H i s m hm]

variable (P) in
/-- **The substitution step** (exact): for `i ∉ R`, the middle worlds of `insert i R` and of `R`
for row `i` give every program the same law. -/
theorem shift_step (R : Finset P.Row) (hi : i ∉ R)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wmid P encS H (insert i R) i).run Y ρ = (Wmid P encS H R i).run Y ρ := by
  refine row_run_eq _ _ (fun _ => True) (PMF.pure ()) (fun s _ => shiftS H i s) (initR P encS)
    (initR P encS) (fun s _ => (shift_frame H i s).1) (fun s _ => (shift_frame H i s).2.1)
    (fun s _ r => shift_set H i s r) (fun s _ => (shift_frame H i s).2.2.1)
    (fun s _ _ => (shift_frame H i s).2.2.2.1) (fun j x s _ _ => shift_input H i j x s)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun s m _ => hsend_shift H i encS R hi s m)
    (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) Y ρ
  simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]
  rfl

end Step

end EchoOT.BatchOTq.Receiver.Rows
