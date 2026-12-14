module

public import QromOT.Security.Passive.Pilot
public import QromOT.Algebra.Passive.Proofs.IdealDefs
public import CslibFrontier.Probability.PMF.Uniform

/-!
# The draws of the passive hybrids, reordered; the two changes of variables of the table

The initial law of every passive hybrid is `(drawAll …).eval.map (eagerOf H cfg)`. Steps 0b and 6
change variables in the table `T₀`, the flight-1 nonce `n` and the uniform keys `K`, for fixed
packet hash, raw choice and key coins. This file puts those draws next to each other
(`drawAll_map_eq`) and states the two changes of variables on the PMF level:

* `cells_bind` (step 0b): for fixed `b` and key coins, the table programmed with the honest key on
  branch `bᵢ` and a uniform key on the other, with the pads of branch `b` of the nonce, has the law
  of a uniform table with uniform pads (`FirstFlight.cellEquiv`);
* `uniformProgram_bind` (step 6, A5): for a fixed flight 1, the table programmed with uniform pads
  and uniform keys on both branches is uniform (`Ideal.progEquiv`).

## Main results

* `drawAll_map_eq`: the draws in the order `Hb, b, kc, T₀, n, K, ρ, ab, sc, tl, c, W, U`.
* `uniform_keys_branch`: of two uniform keys per row, the one of branch `bᵢ + 1` is uniform.
* `uniform_nonce_bind`: a uniform nonce is a uniform flight 1 and uniform pads.
* `cells_bind`, `uniformProgram_bind`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Prog

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Uniform draws -/

/-- The keys of the two branches of every row, split by `b`: branch `bᵢ + 1` and branch `bᵢ`. -/
def keysEquiv (b : P.Row → ZMod 2) :
    (P.Row → ZMod 2 → P.Key) ≃ (P.Row → P.Key) × (P.Row → P.Key) where
  toFun K := (fun i => K i (b i + 1), fun i => K i (b i))
  invFun p i a := if a = b i then p.2 i else p.1 i
  left_inv K := by
    funext i a
    dsimp only
    split_ifs with h
    · rw [h]
    · rcases FirstFlight.zmod2_eq_or a (b i) with rfl | rfl
      · exact absurd rfl h
      · rfl
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp
    · simp

/-- **Of two uniform keys per row, the key of branch `bᵢ + 1` is uniform.** -/
theorem uniform_keys_branch {β : Type} (b : P.Row → ZMod 2) (f : (P.Row → ZMod 2 → P.Key) → PMF β)
    (g : (P.Row → P.Key) → PMF β) (hf : ∀ K, f K = g fun i => K i (b i + 1)) :
    (𝒰 (P.Row → ZMod 2 → P.Key)).bind f = (𝒰 (P.Row → P.Key)).bind g := by
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective (keysEquiv b).bijective
    (k := fun p => g p.1) hf, uniform_prod_bind]
  simp only [PMF.bind_const]

/-- **A uniform nonce is a uniform flight 1 and uniform pads.** -/
theorem uniform_nonce_bind {β : Type} (h : FirstNonce P → PMF β) :
    (𝒰 (FirstNonce P)).bind h =
      (𝒰 P.Flight1).bind fun f1 => (𝒰 (P.Row → ZMod 2 → P.Pad)).bind fun z =>
        h (Ideal.nonceOf f1 z) := by
  exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (Ideal.nonceEquiv (P := P)).bijective (k := fun p => h (Ideal.nonceOf p.1 p.2)) (k' := h)
    fun _ => rfl).trans (uniform_prod_bind _)

/-! ### The two changes of variables of the table -/

section Cells

variable [Nonempty P.Table]

/-- **Step 0b's change of variables** (`FirstFlight.cellEquiv`, as `Sender.Prog.cells_law`): for
fixed raw choice `b` and key coins `kc`, the table with the four cells of every row programmed at a
uniform nonce (the honest key on branch `bᵢ`, a uniform key on the other), and the pads of branch
`b` of the nonce, have the law of a uniform table and uniform pads. -/
theorem cells_bind {β : Type} (hpad : ∀ x : P.Pad, x + x = 0) (b : P.Row → ZMod 2)
    (kc : P.Row → P.KeyCoins) (F : P.Table → (P.Row → P.Pad) → (P.Row → P.Pad) → PMF β) :
    ((𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → P.Key)).bind fun K =>
        F (programFirst T₀ (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T₀ K))
          (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i))) =
      (𝒰 P.Table).bind fun T => (𝒰 (P.Row → P.Pad)).bind fun z =>
        (𝒰 (P.Row → P.Pad)).bind fun d => F T z d := by
  set G : P.Table × (P.Row → P.Pad) × (P.Row → P.Pad) × FirstFlight.CellVals P → PMF β :=
    fun y => F y.1 y.2.1 y.2.2.1 with hG
  have hL : ∀ T₀ n K, F (programFirst T₀ (firstFlight n) (firstPads n)
      (FirstFlight.keysOf b kc T₀ K)) (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) =
      G (FirstFlight.cellEquiv b kc hpad (T₀, n, K)) := by
    intro T₀ n K
    simp only [hG, FirstFlight.cellEquiv, Equiv.coe_fn_mk, FirstFlight.programFirst_eq_writeCells]
  simp only [hL]
  rw [show ((𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → P.Key)).bind fun K => G (FirstFlight.cellEquiv b kc hpad (T₀, n, K))) =
      (𝒰 (P.Table × FirstNonce P × (P.Row → P.Key))).bind fun x =>
        G (FirstFlight.cellEquiv b kc hpad x) by
    simp only [uniform_prod_bind]]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (FirstFlight.cellEquiv b kc hpad).bijective (k := G) fun _ => rfl]
  simp only [uniform_prod_bind, hG, PMF.bind_const]

/-- **Step 6's change of variables (A5, `Ideal.progEquiv`)**: for a fixed flight 1, the table with
the four cells of every row programmed with uniform pads and uniform keys on both branches is a
uniform table. The PMF form of `uniformProgram`. -/
theorem uniformProgram_bind {β : Type} (f1 : P.Flight1) (g : P.Table → PMF β) :
    ((𝒰 P.Table).bind fun T => (𝒰 (P.Row → ZMod 2 → P.Pad)).bind fun z =>
      (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K => g (programFirst T f1 z K)) =
      (𝒰 P.Table).bind g := by
  set G : P.Table × FirstFlight.CellVals P → PMF β := fun y => g y.1 with hG
  have hL : ∀ T z K, g (programFirst T f1 z K) = G (Ideal.progEquiv f1 (T, z, K)) := by
    intro T z K
    simp only [hG, Ideal.progEquiv, Equiv.coe_fn_mk, Ideal.programFirst_eq]
  simp only [hL]
  rw [show ((𝒰 P.Table).bind fun T => (𝒰 (P.Row → ZMod 2 → P.Pad)).bind fun z =>
      (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K => G (Ideal.progEquiv f1 (T, z, K))) =
      (𝒰 (P.Table × (P.Row → ZMod 2 → P.Pad) × (P.Row → ZMod 2 → P.Key))).bind fun x =>
        G (Ideal.progEquiv f1 x) by
    simp only [uniform_prod_bind]]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective (Ideal.progEquiv f1).bijective
    (k := G) fun _ => rfl]
  simp only [uniform_prod_bind, hG, PMF.bind_const]

end Cells

/-! ### The draws, reordered -/

section Draws

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The draws of every hybrid, reordered**: the packet hash, the raw choice and the key coins
first, then the table, the nonce and the uniform keys, then the rest, in `drawAll`'s order. -/
theorem drawAll_map_eq {β : Type} (Φ : Draws P H → β) :
    (drawAll P encS keyS H).eval.map Φ =
      (𝒰 P.BindTable).bind fun Hb => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      (samplePi (ι := P.Row) keyS).eval.bind fun kc =>
      (𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K => (𝒰 P.Seed).bind fun ρ =>
      (𝒰 P.OutSeed).bind fun ab => (sendCoinsS P encS).eval.bind fun sc =>
      (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => (𝒰 (Fin P.n → ZMod 2)).bind fun c =>
      (𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
      PMF.pure (Φ ⟨T₀, Hb, n, b, kc, K, ρ, ab, sc, tl, c, W, U⟩) := by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  rw [PMF.bind_comm (𝒰 P.Table)]
  refine congrArg _ (funext fun Hb => ?_)
  simp only [PMF.bind_comm (𝒰 (FirstNonce P)) (𝒰 (P.Row → ZMod 2))]
  rw [PMF.bind_comm (𝒰 P.Table) (𝒰 (P.Row → ZMod 2))]
  refine congrArg _ (funext fun b => ?_)
  simp only [PMF.bind_comm (𝒰 (FirstNonce P)) (samplePi (ι := P.Row) keyS).eval]
  rw [PMF.bind_comm (𝒰 P.Table) (samplePi (ι := P.Row) keyS).eval]

end Draws

end QromOT.BatchOTq.Passive.Prog
