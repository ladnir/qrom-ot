module

public import QromOT.Security.Receiver.Hidden.Core

/-!
# The tables of step 6: the embedding, the overwrite, and their uniform laws

Step 6 compares the salt side of the rows-end core with the salt side of the hidden core, with the
nonce `Δ`. The rows-end side reads the main table at the opposite tag cells shifted by `Δ` and, at
flight 6, at the unselected output cells shifted by `Δ`. This file collects the table algebra and
the two changes of variables that remove those reads (the old parts (i) and (iii)):

* **(i), the embedding.** `readW r Δ T` reads the `Δ`-shifted opposite tag cells into a table
  `W : WTab P`; `HiddenSpike.emb r Δ W T` writes them back. For fixed `r` and `Δ`,
  `(T, W) ↦ (emb r Δ W T, readW r Δ T)` is an involution (`readW_emb`, `emb_readW_emb`), so for
  independent uniform `T` and `W` the pair `(emb r Δ W T, readW r Δ T)` is again uniform
  (`uniform_bind_emb`).
* **(iii), the overwrite.** `HiddenSpike.setOut ζ cx o U` overwrites the output cells `(ζ, j, cx j)`
  by `o j`. For independent uniform `U` and `oM`, `setOut ζ cx (oM - mb) U` is uniform
  (`uniform_bind_setOut`), by the involution `(U, oM) ↦ (setOut ζ cx (oM - mb) U, U(cx) + mb)`.

## Flight 6 and the side-A table

* `f6D_setOut`: the honest flight 6 with difference `Δ`, read from a table whose slice of `ζ` is
  `setOut ζ (cxf r f5 Δ) (oM - mbar) U`, is the hidden flight 6 with unselected ciphertexts `oM`.
* `tabA`: side A's main table in step 6, `HiddenSpike.tableA` at the view of a state of the hidden
  salt world. `tabA_pre`, `tabA_fire`: its value before and right after flight 6.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Hidden

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.SaltFlat (FState)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL WTab xj yj emb tagsD tagsO hiddenF6 mbar cxf
  setOut outCells HView tableA tableB emb_of_ne_bit setOut_out_cell setOut_out_ne
  lam_self lam_succ tagsD_emb)

variable {P : Params}

/-! ### Uniform laws under an involution -/

section Invol

variable {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- **An involution of a pair of independent uniform draws keeps their law.** -/
theorem uniform_bind_invol (φ : α × β → α × β) (hφ : Function.Involutive φ)
    (f : α × β → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f (φ (a, b))) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f (a, b) := by
  have hmap : (PMF.uniformOfFintype (α × β)).map φ = PMF.uniformOfFintype (α × β) :=
    PMF.uniformOfFintype_map_equiv hφ.toPerm
  rw [← uniform_prod_bind (fun p => f (φ p)), ← uniform_prod_bind f]
  conv_rhs => rw [← hmap]
  rw [PMF.bind_map]
  rfl

end Invol

/-! ### The embedding (old part (i)) -/

/-- The table of the `Δ`-shifted opposite tag cells of `T`: at `(η', ρ', j)`, the bit tag
`(η', ρ', j, π xⱼ + 1, xⱼ + Δ)`. -/
def readW (r : P.Row → P.L) (Δ : P.L) (T : P.Table) : WTab P :=
  fun e => T.bit e.1 e.2.1 e.2.2 (P.π (xj r T e.2.1 e.2.2) + 1) (xj r T e.2.1 e.2.2 + Δ)

theorem readW_emb (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (T : P.Table) :
    readW r Δ (emb r Δ W T) = W := by
  funext ⟨η', ρ', j⟩
  simp only [readW, Params.Table.bit, emb, HiddenSpike.xj_emb, and_self, ↓reduceIte]

theorem emb_readW_emb (r : P.Row → P.L) (Δ : P.L) (W₀ : WTab P) (T : P.Table) :
    emb r Δ (readW r Δ T) (emb r Δ W₀ T) = T := by
  funext ⟨d, x⟩
  cases d with
  | bit =>
    obtain ⟨η', ρ', j, v, x⟩ := x
    simp only [emb, HiddenSpike.xj_emb]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      rfl
    · rfl
  | _ => rfl

theorem emb_readW (r : P.Row → P.L) (Δ : P.L) (T : P.Table) : emb r Δ (readW r Δ T) T = T := by
  funext ⟨d, x⟩
  cases d with
  | bit =>
    obtain ⟨η', ρ', j, v, x⟩ := x
    simp only [emb]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      rfl
    · rfl
  | _ => rfl

/-- **The embedding keeps the uniform law** (old part (i)): for independent uniform `T` and `W`,
the pair `(emb r Δ W T, readW r Δ T)` is again independent and uniform. -/
theorem uniform_bind_emb [Nonempty P.Table] {γ : Type} (r : P.Row → P.L) (Δ : P.L)
    (f : P.Table → WTab P → PMF γ) :
    ((PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype (WTab P)).bind fun W₀ =>
      f (emb r Δ W₀ T) (readW r Δ T)) =
      (PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype (WTab P)).bind fun W =>
        f T W := by
  have hφ : Function.Involutive fun p : P.Table × WTab P => (emb r Δ p.2 p.1, readW r Δ p.1) := by
    rintro ⟨T, W₀⟩
    simp only [readW_emb, emb_readW_emb]
  exact uniform_bind_invol _ hφ fun p => f p.1 p.2

/-- **The tags of the embedded table** are the hidden tags read from `W = readW r Δ cur`. -/
theorem tagsO_emb (r : P.Row → P.L) (η : P.Salt) (Δ : OddL P) (W₀ : WTab P) (cur : P.Table)
    (ρ : P.Seed) :
    tagsO r η (emb r Δ.1 W₀ cur) (fun j => readW r Δ.1 cur (η, ρ, j)) ρ = tagsD r η cur Δ.1 ρ := by
  rw [← tagsD_emb r η Δ (readW r Δ.1 cur) (emb r Δ.1 W₀ cur) ρ, emb_readW_emb]

/-! ### The overwrite (old part (iii)) -/

theorem setOut_setOut (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o o' : Fin P.n → P.M)
    (U : P.Table) : setOut ζ cx o (setOut ζ cx o' U) = setOut ζ cx o U := by
  funext ⟨d, x⟩
  cases d with
  | out =>
    obtain ⟨ζ', j, v, x⟩ := x
    simp only [setOut]
    split_ifs <;> rfl
  | _ => rfl

theorem setOut_self (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (U : P.Table) :
    setOut ζ cx (fun j => U.out ζ j (cx j).1 (cx j).2) U = U := by
  funext ⟨d, x⟩
  cases d with
  | out =>
    obtain ⟨ζ', j, v, x⟩ := x
    simp only [setOut]
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      rfl
    · rfl
  | _ => rfl

/-- **The overwrite keeps the uniform law** (old part (iii)): for independent uniform `U` and `oM`,
the table `setOut ζ cx (oM - mb) U` is uniform. -/
theorem uniform_bind_setOut [Nonempty P.Table] {γ : Type} (ζ : P.OutSalt)
    (cx : Fin P.n → ZMod 2 × P.L) (mb : Fin P.n → P.M) (f : P.Table → PMF γ) :
    ((PMF.uniformOfFintype P.Table).bind fun U => (PMF.uniformOfFintype (Fin P.n → P.M)).bind
      fun oM => f (setOut ζ cx (fun j => oM j - mb j) U)) =
        (PMF.uniformOfFintype P.Table).bind f := by
  let ψ : P.Table × (Fin P.n → P.M) → P.Table × (Fin P.n → P.M) := fun p =>
    (setOut ζ cx (fun j => p.2 j - mb j) p.1, fun j => p.1.out ζ j (cx j).1 (cx j).2 + mb j)
  have hψ : Function.Involutive ψ := by
    rintro ⟨U, oM⟩
    refine Prod.ext ?_ ?_
    · simp only [ψ, setOut_setOut, add_sub_cancel_right]
      exact setOut_self ζ cx U
    · funext j
      simp only [ψ, Params.Table.out]
      rw [setOut_out_cell ζ cx _ U j _ _ rfl rfl, sub_add_cancel]
  have h := uniform_bind_invol ψ hψ fun p => f p.1
  simp only [ψ, PMF.bind_const] at h
  exact h

/-! ### Flight 6 -/

/-- **Flight 6 after the overwrite** (old part (iii)): the honest flight 6 with difference `Δ`, read
from a table whose slice of `ζ` is `setOut ζ (cxf r f5 Δ) (oM - mbar) U`, is the hidden flight 6
with unselected ciphertexts `oM`, read from any table whose slice of `ζ` is `U`. -/
theorem f6D_setOut (r : P.Row → P.L) (ζ : P.OutSalt) (Δ : OddL P) (msgs : P.Pairs)
    (f5 : P.Flight5) (oM : Fin P.n → P.M) (U cur T : P.Table) :
    f6D r ζ ((outSlice P ζ).piecewise
        (setOut ζ (cxf r f5 Δ.1) (fun j => oM j - mbar r msgs f5 j) U) cur) Δ.1 msgs f5 =
      hiddenF6 r ζ ((outSlice P ζ).piecewise U T) msgs f5 oM := by
  have hmem : ∀ j w x, (⟨.out, (ζ, j, w, x)⟩ : P.Addr) ∈ outSlice P ζ := fun _ _ _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  funext j h
  simp only [f6D, hiddenF6, Params.Table.out, Finset.piecewise_eq_of_mem _ _ _ (hmem _ _ _)]
  rcases zmod2_eq_or h (P.π (yj r f5 j) + f5.2 j) with rfl | rfl
  · have e : P.π (yj r f5 j) + f5.2 j + f5.2 j = P.π (yj r f5 j) := by
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [e, lam_self, setOut_out_ne ζ _ _ U j _ _ fun hv => zmod2_succ_ne _ hv.symm]
    simp only [↓reduceIte]
  · have e : P.π (yj r f5 j) + f5.2 j + 1 + f5.2 j = P.π (yj r f5 j) + 1 := by
      rw [add_right_comm, add_assoc (P.π _), zmod2_add_self, add_zero]
    rw [e, lam_succ, setOut_out_cell ζ (cxf r f5 Δ.1) _ U j (P.π (yj r f5 j) + 1)
      (yj r f5 j + Δ.1) rfl rfl]
    simp only [zmod2_succ_ne, ↓reduceIte, mbar]
    exact add_sub_cancel _ _

/-! ### Side A's table in step 6 -/

variable {R : RowsPart P}

/-- The post-flight-6 data of a hidden core state: the flight 5 acted on, and the values
`oM - mbar` that side A writes to the unselected output cells. -/
def postOf (k : HState P R (HX P)) : Option (P.Flight5 × (Fin P.n → P.M)) :=
  match k.phase with
  | .done f5 msgs => some (f5, fun j => k.x.2 j - mbar k.r msgs f5 j)
  | _ => none

/-- The view of a state of the hidden salt world, as `HiddenSpike.HView` sees it: the current table
stands for both `T` and `U`. -/
def vw (f : FState P (HState P R (HX P))) : HView P :=
  ⟨f.core.r, f.core.ζ, f.cur, f.core.x.1, f.cur, postOf f.core⟩

/-- **Side A's main table in step 6** at the nonce `n`: the embedding of `W` at the `n`-shifted
opposite tag cells; after flight 6, also the overwrite of the `n`-shifted unselected output cells by
`oM - mbar`. -/
def tabA (n : OddL P) (f : FState P (HState P R (HX P))) : P.Table := tableA n (vw f)

/-- Side B's table, in the view, is the current table. -/
theorem tableB_vw (f : FState P (HState P R (HX P))) : tableB (vw f) = f.cur := by
  simp only [tableB, vw]
  split
  · rfl
  · exact Finset.piecewise_same _ _

/-- Before flight 6, side A's table is the embedding. -/
theorem tabA_pre (n : OddL P) (f : FState P (HState P R (HX P)))
    (hf : f.core.phase.isDone = false) :
    tabA n f = emb f.core.r n.1 f.core.x.1 f.cur := by
  have : postOf f.core = none := by
    unfold postOf
    split
    · simp_all [HPhase.isDone]
    · rfl
  dsimp only [tabA, tableA, vw]
  rw [this]

/-- After flight 6, side A's table is the embedding with the overwrite on the slice of `ζ`. -/
theorem tabA_post (n : OddL P) (f : FState P (HState P R (HX P))) {f5 : P.Flight5}
    {o : Fin P.n → P.M} (h : postOf f.core = some (f5, o)) :
    tabA n f = (outSlice P f.core.ζ).piecewise (setOut f.core.ζ (cxf f.core.r f5 n.1) o f.cur)
      (emb f.core.r n.1 f.core.x.1 f.cur) := by
  dsimp only [tabA, tableA, vw]
  rw [h]; rfl

/-- Overwriting output cells of the slice of `ζ` commutes with taking that slice from `U`. -/
theorem setOut_piecewise_mem (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o : Fin P.n → P.M)
    (U T : P.Table) (a : P.Addr) (ha : a ∈ outSlice P ζ) :
    setOut ζ cx o ((outSlice P ζ).piecewise U T) a = setOut ζ cx o U a := by
  obtain ⟨d, x⟩ := a
  cases d with
  | out =>
    obtain ⟨ζ', j, v, x⟩ := x
    simp only [setOut]
    split_ifs
    · rfl
    · exact Finset.piecewise_eq_of_mem _ _ _ ha
  | _ => exact Finset.piecewise_eq_of_mem _ _ _ ha

/-- Off the slice of `ζ`, the embedding of a table whose slice of `ζ` is replaced is the embedding
of the table. -/
theorem emb_piecewise_not_mem (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (ζ : P.OutSalt)
    (U T : P.Table) (a : P.Addr) (ha : a ∉ outSlice P ζ) :
    emb r Δ W ((outSlice P ζ).piecewise U T) a = emb r Δ W T a := by
  have hx : ∀ ρ j, xj r ((outSlice P ζ).piecewise U T) ρ j = xj r T ρ j :=
    xj_congr fun ρ => piecewise_out (d := .checkExp) (by simp) ρ ζ U T
  obtain ⟨d, x⟩ := a
  cases d with
  | bit =>
    obtain ⟨η', ρ', j, v, x⟩ := x
    simp only [emb, hx]
    split_ifs
    · rfl
    · exact Finset.piecewise_eq_of_notMem _ _ _ ha
  | _ => exact Finset.piecewise_eq_of_notMem _ _ _ ha

/-- **Side A's table right after flight 6**: when the current table is `(outSlice ζ).piecewise U T`
with `T = emb r Δ W₀ cur`, the coin `W` is `readW r Δ cur` and the phase records `(f5, msgs)`, side
A's table at `Δ` is `cur` with the slice of `ζ` taken from `setOut ζ (cxf r f5 Δ) (oM - mbar) U`. -/
theorem tabA_fire (Δ : OddL P) (k : HState P R (HX P)) (cur U : P.Table) (W₀ : WTab P)
    (f5 : P.Flight5) (msgs : P.Pairs) (hph : k.phase = .done f5 msgs)
    (hW : k.x.1 = readW k.r Δ.1 cur) :
    tabA Δ ⟨k, (outSlice P k.ζ).piecewise U (emb k.r Δ.1 W₀ cur),
      (outSlice P k.ζ).piecewise U (emb k.r Δ.1 W₀ cur)⟩ =
      (outSlice P k.ζ).piecewise
        (setOut k.ζ (cxf k.r f5 Δ.1) (fun j => k.x.2 j - mbar k.r msgs f5 j) U) cur := by
  have hp : postOf k = some (f5, fun j => k.x.2 j - mbar k.r msgs f5 j) := by
    simp only [postOf, hph]
  rw [tabA_post Δ ⟨k, _, _⟩ hp]
  funext a
  by_cases ha : a ∈ outSlice P k.ζ
  · rw [Finset.piecewise_eq_of_mem _ _ _ ha, Finset.piecewise_eq_of_mem _ _ _ ha,
      setOut_piecewise_mem _ _ _ _ _ a ha]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ ha, Finset.piecewise_eq_of_notMem _ _ _ ha,
      emb_piecewise_not_mem _ _ _ _ _ _ a ha, hW, emb_readW_emb]

end QromOT.BatchOTq.Receiver.Hidden
