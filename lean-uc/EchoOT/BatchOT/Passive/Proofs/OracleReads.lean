module

public import EchoOT.BatchOT.Passive.Proofs.OracleDefs
public import EchoOT.BatchOT.Sender.Proofs.FirstFlight
public import EchoOT.BatchOT.Label

/-!
# The cover bound and the `embT` read lemmas (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Proofs/Oracle.lean`, for the passive round P1(e)
(steps 5a and 5):

* lines 45–154: the cover bound of one hidden-cell equation (`mix_add`, `mix_single`,
  `mix_zero_left`, `lam_of_eq`, `lam_of_ne`, `neg_eq_self`, `cover_core`, `outRow_ne_zero`,
  `mem_hiddenCells`);
* lines 158–185: `hiddenCover : HiddenCover P` (A4);
* lines 281–361 and 386–404: the read lemmas of the embedding (`embP_not_mem`, `checkExp_embT`,
  `gamma_embT`, `embT_bit_hidden`, `embT_out_hidden`, `embT_read`, `readW_embT`, `readY_embT`,
  `programFirst_embT`);
* lines 464–466 and 475–492: `tags_embT` (the honest tags on an embedded table are `hiddenTags`).

The definitions `Nonce`, `embP`, `embT`, `readW`, `readY` are those of the excerpt `OracleDefs`.
Not copied: the averages (`sw`, `triple`, `reorder`, `expect_embT`: the old expectation calculus), the
views and the oracle step (the old execution model).
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive.Proofs

open Finset
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)
open scoped BigOperators

namespace Oracle

variable {P : Params}

/-! ### The cover bound -/

section Cover

theorem mix_add (a : P.Row → ZMod 2) (r s : P.Row → P.L) : mix a (r + s) = mix a r + mix a s := by
  simp only [mix, Pi.add_apply, smul_add, sum_add_distrib]

theorem mix_single (a : P.Row → ZMod 2) (i₀ : P.Row) (ha : a i₀ = 1) (y : P.L) :
    mix a (Pi.single i₀ y) = y := by
  simp only [mix]
  rw [Finset.sum_eq_single i₀]
  · simp only [Pi.single_eq_same, ha, one_smul]
  · intro i _ hi
    simp only [Pi.single_eq_of_ne hi, smul_zero]
  · intro h
    exact absurd (mem_univ i₀) h

theorem mix_zero_left (r : P.Row → P.L) : mix (0 : P.Row → ZMod 2) r = 0 := by
  simp only [mix, Pi.zero_apply, zero_smul, sum_const_zero]

/-- `λ_v(z)` with difference `D`: `z` when `π z = v`, `z + D` otherwise. -/
theorem lam_of_eq (D z : P.L) (v : ZMod 2) (h : P.π z = v) : lam P.π D v z = z := by
  simp only [lam, h, zmod2_add_self, zero_smul, add_zero]

theorem lam_of_ne (D z : P.L) (v : ZMod 2) (h : P.π z ≠ v) : lam P.π D v z = z + D := by
  have hz : P.π z = v + 1 :=
    (CorruptSender.Proofs.FirstFlight.zmod2_eq_or (P.π z) v).resolve_left h
  have h1 : v + P.π z = 1 := by rw [hz, ← add_assoc, zmod2_add_self, zero_add]
  simp only [lam, h1, one_smul]

theorem neg_eq_self (y : P.L) : -y = y :=
  neg_eq_of_add_eq_zero_left (add_self_eq_zero_of_zmod2 y)

/-- **Cover of one hidden-cell equation.** For a column `a` and slot `v` other than slot `0` of
the zero column, at most `|Row → L|` nonces `(r, Δ₀)` solve `x = λ_v(aᵀ r)` with difference
`Δ₀ + Γ`. -/
theorem cover_core (a : P.Row → ZMod 2) (v : ZMod 2) (x Γ : P.L) (h : ¬ (a = 0 ∧ v = 0)) :
    (univ.filter fun n : Nonce P => x = lam P.π (n.2.1 + Γ) v (mix a n.1)).card ≤
      Fintype.card (P.Row → P.L) := by
  classical
  rcases isEmpty_or_nonempty {Δ : P.L // P.π Δ = 1} with hN | hN
  · have : IsEmpty (Nonce P) := inferInstance
    simp only [univ_eq_empty, filter_empty, card_empty, zero_le]
  obtain ⟨e⟩ := hN
  by_cases ha : a = 0
  · -- only the second branch: `x = Δ₀ + Γ`
    have hv : v ≠ 0 := fun hv => h ⟨ha, hv⟩
    refine (card_le_card_of_injOn (fun n : Nonce P => n.1) (fun _ _ => by simp) ?_).trans_eq
      card_univ
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hn₁ hn₂
    have hz : ∀ r : P.Row → P.L, P.π (mix a r) ≠ v := by
      intro r
      rw [ha, mix_zero_left, map_zero]
      exact fun h0 => hv h0.symm
    rw [lam_of_ne _ _ _ (hz _), ha, mix_zero_left, zero_add] at hn₁ hn₂
    exact Prod.ext heq (Subtype.ext (add_right_cancel (hn₁.symm.trans hn₂)))
  -- a row `i₀` with `a i₀ = 1`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ = 1 := by
    by_contra hne
    exact ha (funext fun i => (zmod2_cases (a i)).resolve_right fun h1 => hne ⟨i, h1⟩)
  let f : Nonce P → P.Row → P.L := fun n =>
    if P.π (mix a n.1) = v then n.1 + Pi.single i₀ (n.2.1 + e.1) else n.1
  refine (card_le_card_of_injOn f (fun _ _ => by simp) ?_).trans_eq card_univ
  intro n₁ hn₁ n₂ hn₂ heq
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hn₁ hn₂
  obtain ⟨r₁, Δ₁⟩ := n₁
  obtain ⟨r₂, Δ₂⟩ := n₂
  simp only at hn₁ hn₂
  have he1 : P.π e.1 = 1 := e.2
  by_cases h₁ : P.π (mix a r₁) = v <;> by_cases h₂ : P.π (mix a r₂) = v <;>
    simp only [f, h₁, h₂, ↓reduceIte] at heq
  · -- both on the first branch
    rw [lam_of_eq _ _ _ h₁] at hn₁
    rw [lam_of_eq _ _ _ h₂] at hn₂
    have hm := congrArg (mix a) heq
    rw [mix_add, mix_add, mix_single a i₀ hi₀, mix_single a i₀ hi₀, ← hn₁, ← hn₂] at hm
    have hΔ : Δ₁ = Δ₂ := Subtype.ext (add_right_cancel (add_left_cancel hm))
    subst hΔ
    exact Prod.ext (add_right_cancel heq) rfl
  · -- first and second branch: the images have different public bits
    exfalso
    apply h₂
    rw [← heq, mix_add, mix_single a i₀ hi₀, map_add, map_add, h₁, Δ₁.2, he1, zmod2_add_self,
      add_zero]
  · exfalso
    apply h₁
    rw [heq, mix_add, mix_single a i₀ hi₀, map_add, map_add, h₂, Δ₂.2, he1, zmod2_add_self,
      add_zero]
  · -- both on the second branch: `Δ₀ = x + aᵀ r + Γ`
    subst heq
    rw [lam_of_ne _ _ _ h₁] at hn₁
    rw [lam_of_ne _ _ _ h₂] at hn₂
    have hΔ : Δ₁ = Δ₂ := Subtype.ext (add_right_cancel (add_left_cancel (hn₁.symm.trans hn₂)))
    rw [hΔ]

/-- Every row of `B` is nonzero when the output map is onto. -/
theorem outRow_ne_zero (hO : OutOnto P) (ab : P.OutSeed) (j : Fin P.n) : P.outRow ab j ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ := hO ab fun _ => 1
  have := congrFun hb j
  simp only [h0, dot, Pi.zero_apply, zero_mul, sum_const_zero] at this
  exact zero_ne_one this

theorem mem_hiddenCells {cv : P.CheckVal} {Γ : P.L} {η : P.Salt} {ρ : P.Seed} {ζ : P.OutSalt}
    {ab : P.OutSeed} {n : Nonce P} {a : P.Addr} :
    a ∈ hiddenCells P cv Γ η ρ ζ ab n ↔ hiddenCell P cv Γ η ρ ζ ab n a = true := by
  simp only [hiddenCells, mem_filter, mem_univ, true_and]

end Cover

end Oracle

open Oracle in
/-- **(A4) Cover bound of the hidden cells.** -/
theorem hiddenCover (P : Params) : HiddenCover P := by
  intro hO cv Γ η ρ ζ ab a
  classical
  rcases a with ⟨d, y⟩
  cases d with
  | bit =>
    rcases y with ⟨η', ρ', j, v, x⟩
    by_cases hc : η' = η ∧ ρ' = ρ ∧ ¬ (P.column cv j = 0 ∧ v = 0)
    · refine le_trans (card_le_card fun n hn => ?_) (cover_core (P.column cv j) v x Γ hc.2.2)
      simp only [mem_filter, mem_univ, true_and, mem_hiddenCells, hiddenCell,
        decide_eq_true_eq] at hn ⊢
      exact hn.2.2.2
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n _ hn => hc ?_)).trans_le
        (Nat.zero_le _)
      simp only [mem_hiddenCells, hiddenCell, decide_eq_true_eq] at hn
      exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
  | out =>
    rcases y with ⟨ζ', j, s, x⟩
    refine le_trans (card_le_card fun n hn => ?_)
      (cover_core (P.outRow ab j) s x Γ fun h => outRow_ne_zero hO ab j h.1)
    simp only [mem_filter, mem_univ, true_and, mem_hiddenCells, hiddenCell,
      decide_eq_true_eq] at hn ⊢
    exact hn.2
  | _ =>
    refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n _ hn => ?_)).trans_le (Nat.zero_le _)
    simp [mem_hiddenCells, hiddenCell] at hn

namespace Oracle

variable {P : Params}

section Embed

variable (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed) (n : Nonce P)
  (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M)

theorem embP_not_mem (cv : P.CheckVal) (Γ : P.L) (T : P.Table) (x : P.Addr)
    (hx : x ∉ hiddenCells P cv Γ η ρ ζ ab n) : embP cv Γ η ρ ζ ab n W Y T x = T x := by
  rcases x with ⟨d, y⟩
  cases d with
  | bit =>
    rcases y with ⟨η', ρ', j, v, x⟩
    have hc : ¬ (η' = η ∧ ρ' = ρ ∧ ¬ (P.column cv j = 0 ∧ v = 0) ∧
        x = lam P.π (n.2.1 + Γ) v (mix (P.column cv j) n.1)) := fun hc =>
      hx (mem_hiddenCells.mpr (decide_eq_true hc))
    rw [embP, ite_eq_right hc]
  | out =>
    rcases y with ⟨ζ', j, s, x⟩
    have hc : ¬ (ζ' = ζ ∧ x = lam P.π (n.2.1 + Γ) s (mix (P.outRow ab j) n.1)) := fun hc =>
      hx (mem_hiddenCells.mpr (decide_eq_true hc))
    rw [embP, ite_eq_right hc]
  | _ => rfl

theorem checkExp_embT (T : P.Table) (ρ' : P.Seed) :
    (embT η ρ ζ ab n W Y T).checkExp ρ' = T.checkExp ρ' := rfl

theorem gamma_embT (T : P.Table) (ρ' : P.Seed) :
    (embT η ρ ζ ab n W Y T).gamma ρ' = T.gamma ρ' := rfl

theorem embT_bit_hidden (T : P.Table) {j : P.Check} {v : ZMod 2}
    (h : ¬ (P.column (T.checkExp ρ) j = 0 ∧ v = 0)) :
    (embT η ρ ζ ab n W Y T).bit η ρ j v
      (lam P.π (n.2.1 + T.gamma ρ) v (mix (P.column (T.checkExp ρ) j) n.1)) = W j v := by
  unfold embT Params.Table.bit
  rw [embP, ite_eq_left ⟨rfl, rfl, h, rfl⟩]

theorem embT_out_hidden (T : P.Table) (j : Fin P.n) (s : ZMod 2) :
    (embT η ρ ζ ab n W Y T).out ζ j s
      (lam P.π (n.2.1 + T.gamma ρ) s (mix (P.outRow ab j) n.1)) = Y j s := by
  unfold embT Params.Table.out
  rw [embP, ite_eq_left ⟨rfl, rfl⟩]

theorem embT_read (T : P.Table) :
    embT η ρ ζ ab n (readW η ρ n T W) (readY ρ ζ ab n T) (embT η ρ ζ ab n W Y T) = T := by
  funext a
  rcases a with ⟨d, y⟩
  cases d with
  | bit =>
    rcases y with ⟨η', ρ', j, v, x⟩
    change embP (T.checkExp ρ) (T.gamma ρ) η ρ ζ ab n (readW η ρ n T W) (readY ρ ζ ab n T)
      (embT η ρ ζ ab n W Y T) ⟨.bit, (η', ρ', j, v, x)⟩ = T ⟨.bit, (η', ρ', j, v, x)⟩
    by_cases hc : η' = η ∧ ρ' = ρ ∧ ¬ (P.column (T.checkExp ρ) j = 0 ∧ v = 0) ∧
        x = lam P.π (n.2.1 + T.gamma ρ) v (mix (P.column (T.checkExp ρ) j) n.1)
    · rw [embP, ite_eq_left hc]
      obtain ⟨rfl, rfl, h, rfl⟩ := hc
      unfold readW
      rw [ite_eq_left h]
      rfl
    · rw [embP, ite_eq_right hc]
      unfold embT
      rw [embP, ite_eq_right hc]
  | out =>
    rcases y with ⟨ζ', j, s, x⟩
    change embP (T.checkExp ρ) (T.gamma ρ) η ρ ζ ab n (readW η ρ n T W) (readY ρ ζ ab n T)
      (embT η ρ ζ ab n W Y T) ⟨.out, (ζ', j, s, x)⟩ = T ⟨.out, (ζ', j, s, x)⟩
    by_cases hc : ζ' = ζ ∧ x = lam P.π (n.2.1 + T.gamma ρ) s (mix (P.outRow ab j) n.1)
    · rw [embP, ite_eq_left hc]
      obtain ⟨rfl, rfl⟩ := hc
      rfl
    · rw [embP, ite_eq_right hc]
      unfold embT
      rw [embP, ite_eq_right hc]
  | _ => rfl

theorem readW_embT (T : P.Table) :
    readW η ρ n (embT η ρ ζ ab n W Y T) (readW η ρ n T W) = W := by
  funext j v
  by_cases h : P.column (T.checkExp ρ) j = 0 ∧ v = 0
  · simp only [readW, checkExp_embT, h, not_true_eq_false, and_self, ↓reduceIte]
  · simp only [readW, checkExp_embT, gamma_embT, h, not_false_eq_true, ↓reduceIte,
      embT_bit_hidden η ρ ζ ab n W Y T h]

theorem readY_embT (T : P.Table) : readY ρ ζ ab n (embT η ρ ζ ab n W Y T) = Y := by
  funext j s
  simp only [readY, gamma_embT]
  exact embT_out_hidden η ρ ζ ab n W Y T j s

theorem programFirst_embT (T : P.Table) (f1 : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    programFirst (embT η ρ ζ ab n W Y T) f1 z K = embT η ρ ζ ab n W Y (programFirst T f1 z K) := by
  funext a
  rcases a with ⟨d, y⟩
  cases d with
  | addrH =>
    rcases y with ⟨i, a, t, d⟩
    rfl
  | addrF =>
    rcases y with ⟨i, a, z'⟩
    rfl
  | bit =>
    rcases y with ⟨η', ρ', j, v, x⟩
    rfl
  | out =>
    rcases y with ⟨ζ', j, s, x⟩
    rfl
  | _ => rfl

end Embed

section Views

variable (H : RowHiding P) (msgs : P.Pairs) (σ : P.Choice) (Hb : P.BindTable) (f1 : P.Flight1)
  (η : P.Salt) (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) (ζ : P.OutSalt) (ρ : P.Seed)
  (ab : P.OutSeed) (tl : P.Row → ZMod 2 → H.Tail) (u : Fin P.n → ZMod 2)

theorem tags_embT (n : Nonce P) (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M)
    (X : P.Table) :
    Sender.tags (embT η ρ ζ ab n W Y X) ⟨n.1, n.2, η, D₀, D₁, enc, ζ⟩ ρ =
      hiddenTags (X.checkExp ρ) (fun j => X.bit η ρ j 0 0) W := by
  funext j v
  change (embT η ρ ζ ab n W Y X).bit η ρ j v
      (lam P.π (n.2.1 + X.gamma ρ) v (mix (P.column (X.checkExp ρ) j) n.1)) =
    hiddenTags (X.checkExp ρ) (fun j => X.bit η ρ j 0 0) W j v
  unfold hiddenTags
  by_cases hz : P.column (X.checkExp ρ) j = 0 ∧ v = 0
  · rw [ite_eq_left hz]
    obtain ⟨h0, rfl⟩ := hz
    have hl : lam P.π (n.2.1 + X.gamma ρ) 0 (mix (0 : P.Row → ZMod 2) n.1) = 0 := by
      simp only [lam, mix_zero_left, map_zero, add_zero, zero_smul]
    rw [h0, hl]
    unfold embT Params.Table.bit
    rw [embP, ite_eq_right (fun hc => hc.2.2.1 ⟨h0, rfl⟩)]
  · rw [ite_eq_right hz, embT_bit_hidden η ρ ζ ab n W Y X hz]

end Views

end Oracle

end EchoOT.BatchOT.Passive.Proofs
