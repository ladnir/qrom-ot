module

public import EchoOT.BatchOTq.Receiver.Bind.Worlds

/-!
# Changes of variables of uniform tables, and of the sender's coins

The initial laws of the bind steps are related by changes of variables of uniform draws:

* `unif_bind_equiv`, `unif_comp_equiv`: a uniform law is invariant under a bijection, and a
  uniform table under a relabelling of its domain;
* `unif_swap`: for independent uniform tables `X, Y`, swapping them on a set `S` keeps the law;
* `unif_slice_resample`: overwriting a uniform table on `S` by an independent uniform table keeps
  the law;
* `unif_point_resample`: a uniform table and its value at `L` have the law of a uniform table
  updated at `L` to an independent uniform value;
* `shadow_change`: the change of variables of step 1 (swap `Hb` and `V` on the slice, then
  relabel `V`);
* `sendCoinsS_resalt`, `sendCoinsS_redelta`: the salt `η` and the coin `Δ₀` of the sender's coins
  are uniform and independent of the rest, so they may be drawn again.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Bind

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Probability

local notation "𝒰" => PMF.uniformOfFintype

section Unif

variable {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- A uniform law is invariant under a bijection. -/
theorem unif_bind_equiv (e : α ≃ α) (f : α → PMF γ) :
    ((𝒰 α).bind fun a => f (e a)) = (𝒰 α).bind f := by
  have h : (𝒰 α).map e = 𝒰 α := PMF.uniformOfFintype_map_equiv e
  conv_rhs => rw [← h]
  rw [PMF.bind_map]
  rfl

/-- Two independent uniform draws are one uniform draw of the pair. -/
theorem unif_bind_pair (f : α → β → PMF γ) :
    ((𝒰 α).bind fun a => (𝒰 β).bind (f a)) = (𝒰 (α × β)).bind fun p => f p.1 p.2 := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- A pair of independent uniform draws is invariant under a bijection of pairs. -/
theorem unif_bind_equiv₂ (e : α × β ≃ α × β) (f : α → β → PMF γ) :
    ((𝒰 α).bind fun a => (𝒰 β).bind fun b => f (e (a, b)).1 (e (a, b)).2) =
      (𝒰 α).bind fun a => (𝒰 β).bind (f a) := by
  rw [unif_bind_pair (fun a b => f (e (a, b)).1 (e (a, b)).2), unif_bind_pair f]
  exact unif_bind_equiv e (fun p => f p.1 p.2)

end Unif

section Tables

variable {A B γ : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]

/-- A uniform table relabelled by a bijection of its domain is uniform. -/
theorem unif_comp_equiv (σ : A ≃ A) (f : (A → B) → PMF γ) :
    ((𝒰 (A → B)).bind fun V => f (V ∘ σ)) = (𝒰 (A → B)).bind f :=
  unif_bind_equiv (σ.symm.arrowCongr (Equiv.refl B)) f

/-- **Swapping two independent uniform tables on `S`** keeps their law. -/
theorem unif_swap (S : Finset A) (f : (A → B) → (A → B) → PMF γ) :
    ((𝒰 (A → B)).bind fun X => (𝒰 (A → B)).bind fun Y => f (S.piecewise Y X) (S.piecewise X Y)) =
      (𝒰 (A → B)).bind fun X => (𝒰 (A → B)).bind (f X) := by
  let φ : (A → B) × (A → B) → (A → B) × (A → B) := fun p =>
    (S.piecewise p.2 p.1, S.piecewise p.1 p.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨X, Y⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;>
      by_cases ha : a ∈ S <;> simp [φ, Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem,
          ha]
  exact unif_bind_equiv₂ hφ.toPerm f

/-- **Overwriting a uniform table on `S`** by an independent uniform table keeps its law. -/
theorem unif_slice_resample (S : Finset A) (g : (A → B) → PMF γ) :
    ((𝒰 (A → B)).bind fun H => (𝒰 (A → B)).bind fun F => g (S.piecewise F H)) =
      (𝒰 (A → B)).bind g := by
  have h := unif_swap S (fun X _ => g X)
  simp only [PMF.bind_const] at h
  exact h

/-- **Resampling one entry**: a uniform table and its value at `L` have the law of a uniform table
updated at `L` to an independent uniform value, together with that value. -/
theorem unif_point_resample (L : A) (f : (A → B) → B → PMF γ) :
    ((𝒰 (A → B)).bind fun F => f F (F L)) =
      (𝒰 (A → B)).bind fun F => (𝒰 B).bind fun h => f (Function.update F L h) h := by
  let Ψ : (A → B) × B → (A → B) × B := fun p => (Function.update p.1 L p.2, p.1 L)
  have hΨ : Function.Involutive Ψ := by
    intro p
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update p.1 L p.2) L (p.1 L) = p.1
      rw [Function.update_idem, Function.update_eq_self]
    · change Function.update p.1 L p.2 L = p.2
      rw [Function.update_self]
  have h := unif_bind_equiv₂ hΨ.toPerm (fun F _ => f F (F L))
  simp only [PMF.bind_const] at h
  rw [← h]
  refine congrArg _ (funext fun F => congrArg _ (funext fun b => ?_))
  change f (Function.update F L b) (Function.update F L b L) = _
  rw [Function.update_self]

/-- **The change of variables of step 1.** For independent uniform `Hb` and `V`, the pair
`(Hb, S.piecewise V Hb)` (the packet hash and the shadow) has the law of
`(S.piecewise (V'' ∘ σ) H, H)` for independent uniform `H` and `V''`: swap `Hb` and `V` on `S`,
then relabel `V` by `σ`. -/
theorem shadow_change (S : Finset A) (σ : A ≃ A) (k : (A → B) → (A → B) → PMF γ) :
    ((𝒰 (A → B)).bind fun Hb => (𝒰 (A → B)).bind fun V => k Hb (S.piecewise V Hb)) =
      (𝒰 (A → B)).bind fun H => (𝒰 (A → B)).bind fun V => k (S.piecewise (V ∘ σ) H) H := by
  have hpw : ∀ X Y : A → B, S.piecewise (S.piecewise X Y) (S.piecewise Y X) = X := by
    intro X Y
    funext a
    by_cases ha : a ∈ S <;> simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, ha]
  rw [← unif_swap S (fun Hb V => k Hb (S.piecewise V Hb))]
  simp only [hpw]
  refine congrArg _ (funext fun H => ?_)
  exact (unif_comp_equiv σ (fun V => k (S.piecewise V H) H)).symm

/-- The packet hash alone: `S.piecewise (V'' ∘ σ) H` is uniform. -/
theorem shadow_change_fst (S : Finset A) (σ : A ≃ A) (k : (A → B) → PMF γ) :
    (𝒰 (A → B)).bind k =
      (𝒰 (A → B)).bind fun H => (𝒰 (A → B)).bind fun V => k (S.piecewise (V ∘ σ) H) := by
  have h := shadow_change S σ (fun Hb _ => k Hb)
  simp only [PMF.bind_const] at h
  exact h

end Tables

/-! ### The sender's coins -/

section Coins

variable {P : Params} [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
  [Nonempty P.OutSalt] {γ : Type}

/-- **The salt can be drawn again**: it is uniform and independent of the other coins. -/
theorem sendCoinsS_resalt (encS : ProbComp P.EncCoins) (k : SendCoins P → PMF γ) :
    (sendCoinsS P encS).eval.bind k =
      (sendCoinsS P encS).eval.bind fun c => (𝒰 P.Salt).bind fun n => k { c with η := n } := by
  simp only [sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun Δ₀ => ?_))
  rw [PMF.bind_const]
  simp only [PMF.bind_comm (𝒰 P.Salt)]

/-- **The coin `Δ₀` can be drawn again**: it is uniform and independent of the other coins. -/
theorem sendCoinsS_redelta (encS : ProbComp P.EncCoins) (k : SendCoins P → PMF γ) :
    (sendCoinsS P encS).eval.bind k =
      (sendCoinsS P encS).eval.bind fun c =>
        (𝒰 {Δ : P.L // P.π Δ = 1}).bind fun D => k { c with Δ₀ := D } := by
  simp only [sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.bind_const]
  simp only [PMF.bind_comm (𝒰 {Δ : P.L // P.π Δ = 1})]

end Coins

end EchoOT.BatchOTq.Receiver.Bind
