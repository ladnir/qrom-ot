module

public import QromOT.Grouped.Separation

/-!
# Local choice tables

A group selects a vector of labels with a single choice. One bit per group
gives the binary construction, and two bits per group give the four-way one.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

open Finset
open scoped Classical

variable {L G I A : Type*}

/-- Assemble one label vector from the local choices. -/
def selected (c : G → A → I → L) (b : G → A) (p : G × I) : L := c p.1 (b p.1) p.2

theorem selected_injective {c : G → A → I → L} (hc : ∀ i, Function.Injective (c i)) :
    Function.Injective (selected c) := by
  intro b b' h
  exact funext fun i => hc i (funext fun j => congrFun h (i,j))

variable [AddCommGroup L] [Module (ZMod 2) L]

/-- Add the same public tweak to each selected one bit, regardless of
the labels supplied by the sender. -/
def tweaked (c : (I → ZMod 2) → I → L) (γ : L) (a : I → ZMod 2) (j : I) : L :=
  c a j + a j • γ

theorem collision_unique (c : (I → ZMod 2) → I → L) {a b : I → ZMod 2}
    (hne : a ≠ b) {γ γ' : L} (h : tweaked c γ a = tweaked c γ b)
    (h' : tweaked c γ' a = tweaked c γ' b) : γ = γ' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have e := congrFun h i
  have e' := congrFun h' i
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    simp [tweaked, ha, hb] at hi e e'
  · exact add_left_cancel (e.symm.trans e')
  · exact add_left_cancel (e.trans e'.symm)

variable [Fintype I] [Fintype G]

/-- Every local collision excludes at most one tweak, even if the same
tweak is shared by all groups. For two bits the coefficient is six. -/
theorem tweak_bound {Ω : Type*} [Fintype Ω] (γ : Ω → L) (hγ : Function.Injective γ)
    (c : G → (I → ZMod 2) → I → L) :
    (univ.filter fun ω => ∃ i, ¬ Function.Injective (tweaked (c i) (γ ω))).card ≤
      Fintype.card G * Nat.choose (2 ^ Fintype.card I) 2 := by
  let E (i : G) (a b : I → ZMod 2) (ω : Ω) :=
    a ≠ b ∧ tweaked (c i) (γ ω) a = tweaked (c i) (γ ω) b
  let bad (i : G) := univ.filter fun ω => ∃ a b, E i a b ω
  have local_bound (i : G) : (bad i).card ≤ Nat.choose (2 ^ Fintype.card I) 2 := by
    have hpair : ∀ a b, a ≠ b → (univ.filter (E i a b)).card * 1 ≤ 1 := by
      intro a b hab
      rw [mul_one, card_le_one]
      intro u hu v hv
      exact hγ (collision_unique (c i) hab (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.2)
    have h := unordered_bound (E i) (fun _ _ h => h.1 rfl)
      (fun _ _ _ h => ⟨Ne.symm h.1,h.2.symm⟩) 1 1 hpair
    unfold bad
    simpa only [mul_one, Fintype.card_fun, ZMod.card] using h
  have sub : (univ.filter fun ω => ∃ i, ¬ Function.Injective (tweaked (c i) (γ ω))) ⊆
      univ.biUnion bad := by
    intro ω hω
    obtain ⟨i, hn⟩ := (mem_filter.mp hω).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨a,b,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,a,b,hne,he⟩⟩
  calc
    _ ≤ ∑ i, (bad i).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i : G, Nat.choose (2 ^ Fintype.card I) 2 := sum_le_sum fun i _ => local_bound i
    _ = _ := by simp

end QromOT.BatchOT.Grouped
