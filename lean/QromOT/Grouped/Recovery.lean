module

public import QromOT.Grouped.Extract

/-!
# Payload recovery from a passing anchor
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

open Finset
open scoped Classical

variable {G I A L J : Type*} [Fintype A] [Fintype G] [Fintype I]
  [AddCommGroup L] [Module (ZMod 2) L]
variable (π : L →ₗ[ZMod 2] ZMod 2) (a : J → G × I → ZMod 2)
  (g : J → ZMod 2 → L → ZMod 2) (T : J → ZMod 2 → ZMod 2)
  (c : G → A → I → L)

/-- This set appears only in the proof. The extractor is given one anchor. -/
noncomputable def passing : Finset (G → A) :=
  univ.filter fun b => Accept π a g T (selected c b)

variable {π a g T c} {m : ℕ} (e : G × A × I ≃ Fin m)

theorem extract_or_small (hc : ∀ i, Function.Injective (c i))
    (hs : Separates π a g (selected c)) {anchor : G → A}
    (h : Accept π a g T (selected c anchor)) :
    (passing π a g T c).card ^ 2 ≤ ((Fintype.card A + 1)^2 / 4)^Fintype.card G ∨
      (π (extract c anchor e) = 1 ∧ ∀ b, Accept π a g T (selected c b) →
        Aligned (extract c anchor e) (selected c anchor) (selected c b)) := by
  let P := passing π a g T c
  by_cases hb : ∃ b ∈ P, anchor ≠ b
  · obtain ⟨b,hb,hn⟩ := hb
    obtain ⟨⟨i,j⟩,hπ,ha⟩ := direction_of_pass hs (selected_injective hc) h
      (show Accept π a g T (selected c b) from (mem_filter.mp hb).2) hn
    apply or_iff_not_imp_left.mpr
    intro hbig
    have hmem : selected c anchor (i,j) + selected c b (i,j) ∈ candidates c anchor :=
      mem_image.mpr ⟨(i,b i,j), mem_univ _, rfl⟩
    rw [extract_eq c anchor e P hc hmem (fun u hu => ha u (mem_filter.mp hu).2)
      (lt_of_not_ge hbig)]
    exact ⟨hπ, ha⟩
  · left
    have hcard : P.card ≤ 1 := by
      refine card_le_one.mpr fun b h1 b' h2 => ?_
      have h₁ : anchor = b := by_contra fun hn => hb ⟨b,h1,hn⟩
      have h₂ : anchor = b' := by_contra fun hn => hb ⟨b',h2,hn⟩
      exact h₁.symm.trans h₂
    by_cases hg : Nonempty G
    case neg =>
      let := not_nonempty_iff.mp hg
      simpa [P] using Nat.pow_le_pow_left hcard 2
    have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨anchor (Classical.choice hg)⟩
    have hbase : 0 < (Fintype.card A + 1)^2 / 4 := by
      exact Nat.div_pos (by nlinarith) (by decide)
    exact (Nat.pow_le_pow_left hcard 2).trans (by
      rw [one_pow]; exact Nat.succ_le_of_lt (pow_pos hbase _))

/-- The actual receiver label is the simulator's label in the requested
slot, for *every* output column and private bit. -/
theorem payload_label {δ : L} {x y : G × I → L} (hd : π δ = 1) (hal : Aligned δ x y)
    (col : G × I → ZMod 2) (σ u : ZMod 2) (hu : u = σ + π (mix col y)) :
    lam π δ (σ + u) (mix col x) = mix col y :=
  honest_output π hd col x (slots π x y) (congrArg (mix col) (hal.labels hd)) hu

/-- The simulator can decode both offered messages at the anchor, even for
a maliciously chosen payload. Only the selected one has to match. -/
theorem recover_or_small {M : Type*} [AddCommGroup M]
    (hc : ∀ i, Function.Injective (c i)) (hs : Separates π a g (selected c))
    {anchor : G → A} (h : Accept π a g T (selected c anchor)) :
    (passing π a g T c).card ^ 2 ≤ ((Fintype.card A + 1)^2 / 4)^Fintype.card G ∨
    ∀ b, Accept π a g T (selected c b) → ∀ (col : G × I → ZMod 2)
      (Y : ZMod 2 → M) (H : ZMod 2 → L → M) (σ u : ZMod 2),
      u = σ + π (mix col (selected c b)) →
      Y σ + H (σ + u) (lam π (extract c anchor e) (σ + u) (mix col (selected c anchor))) =
        Y σ + H (σ + u) (mix col (selected c b)) := by
  rcases extract_or_small e hc hs h with hsmall | ⟨hd,ha⟩
  · exact Or.inl hsmall
  right
  intro b hb col Y H σ u hu
  rw [payload_label hd (ha b hb) col σ u hu]

end QromOT.BatchOT.Grouped
