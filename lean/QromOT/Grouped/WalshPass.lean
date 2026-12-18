import QromOT.Grouped.WalshCut
import QromOT.Grouped.WalshProduct

/-! # Exact shape of the passing slot vectors

Conditioned on an anchor and the common odd label difference, a group
allows a subset of its local slots. Each tag then restricts just one parity.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


variable {G I L A J : Type} [Fintype G] [Fintype I] [Fintype A] [Fintype J]
    [DecidableEq G] [DecidableEq I] [AddCommGroup L] [Module (ZMod 2) L]
    (π : L →ₗ[ZMod 2] ZMod 2) (a : J → Cube (G × I))
    (g : J → ZMod 2 → L → ZMod 2) (T : J → ZMod 2 → ZMod 2)
    (c : G → A → I → L)

def options (r : G × I → L) (δ : L) (i : G) :=
  univ.filter fun u : Cube I => ∃ b, ∀ j, c i b j = r (i,j) + u j • δ

def keep (r : G × I → L) (δ : L) (j : J) (v : ZMod 2) : Prop :=
  let l := mix (a j) r + v • δ
  T j (π l) = g j (π l) l

def rangeSlots :=
  univ.image fun b : ↥(passing π a g T c) => π ∘ selected c b.val

theorem slots_bound (r : G × I → L) (δ : L) (hr : ∀ i, π (r i) = 0) (hd : π δ = 1)
    (hal : ∀ b, Accept π a g T (selected c b) →
      selected c b = eff r (fun _ => δ) (π ∘ selected c b)) :
    mass (order I) (ind (rangeSlots π a g T c)) ≤ 1 := by
  let s := options c r δ
  let q := keep π a g T r δ
  have eq (x : Cube (G × I)) : x ∈ rangeSlots π a g T c ↔
      (∀ i, (fun j => x (i,j)) ∈ s i) ∧ ∀ j, q j (a j ⬝ᵥ x) := by
    constructor
    · intro hx
      obtain ⟨b,-,rfl⟩ := mem_image.mp hx
      have hb := (mem_filter.mp b.property).2
      have he := hal b.val hb
      constructor
      · intro i
        exact mem_filter.mpr ⟨mem_univ _,b.val i,fun j => congrFun he (i,j)⟩
      · intro j
        have he' := congrArg (mix (a j)) he
        rw [mix_eff_const] at he'
        have h := hb j
        rw [he'] at h
        exact h
    · rintro ⟨hl,ht⟩
      choose b hb using fun i => (mem_filter.mp (hl i)).2
      have he : selected c b = eff r (fun _ => δ) x := funext fun p => hb p.1 p.2
      have ha : b ∈ passing π a g T c := by
        let : DecidableEq G := fun a b => Classical.propDecidable (a = b)
        refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
        rw [he,mix_eff_const]
        exact ht j
      refine mem_image.mpr ⟨⟨b,ha⟩,mem_univ _,?_⟩
      change π ∘ selected c b = x
      rw [he]
      ext i
      simp [eff,hr,hd]
  have hf : ind (rangeSlots π a g T c) = fun x =>
      if ∀ j, q j (a j ⬝ᵥ x) then blocks (fun i => ind (s i)) x else 0 := by
    funext x
    by_cases h : ∀ i, (fun j => x (i,j)) ∈ s i
    · simp [ind,eq,blocks,h]
    · have hz : blocks (fun i => ind (s i)) x = 0 := by
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [hz]
      simp [ind,eq,h]
  rw [hf]
  exact (cuts_le _ a q _ (order_lo I)).trans (product_bound _)

theorem aligned_bound (base : G × I → L) (δ : L) (hd : π δ = 1)
    (hal : ∀ b, Accept π a g T (selected c b) → Aligned δ base (selected c b)) :
    mass (order I) (ind (rangeSlots π a g T c)) ≤ 1 := by
  let r := fun i => base i + π (base i) • δ
  refine slots_bound π a g T c r δ ?_ hd ?_
  · intro i
    simp [r, hd, add_self_eq_zero_of_zmod2]
  · intro b hb
    have h := (hal b hb).labels hd
    funext i
    have hi := congrFun h i
    simp only [eff,slots,map_add,add_smul,← add_assoc] at hi
    exact hi

end QromOT.BatchOT.Grouped.Walsh
