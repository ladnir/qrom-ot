import QromOT.Security.FiatShamir.FSPacketSeeded
import QromOT.Security.FiatShamir.FSDomainCounts
import QromOT.Security.FiatShamir.SeededImports

/-! # Seeded oracle backends for the four domains

The generic layer of the seeded replacement (milestone M3).

* **Polynomial hashes onto any finite value type** (`PolyHash`). A value type whose
  cardinality is not a power of a prime has no balanced projection from one finite field. A
  `PolyHash X Y` is a finite product of polynomial hashes, one per component `i`, each over its
  own field `F i` followed by an onto additive map `out i : F i →+ G i`, and a bijection of the
  product of the `G i` with `Y`. A product of independent `k`-wise independent families is
  `k`-wise independent (`isKWise_pi`), so the hash with `k` coefficients per component is
  `k`-wise independent (`PolyHash.independent`). Such a hash exists for every finite `X` and
  every finite nonempty `Y`, one component per prime factor of `|Y|` (`PolyHash.nonempty`).
* **The main table is a dependent table** over `Σ d, In d` with values `Out d`. With one
  independent family per `d`, the family of tables fools every function of at most `k` table
  entries exactly (`fools_sigma`).
* **Adaptive replacement for a dependent table** (`seeded_run_dep`, `run_reinit_fools`): the
  degree argument of `PacketHashAdaptive` for tables `(x : X) → Val x`.
* **Seeded backends** (`seededRO`): a table oracle whose state is a seed and whose table is a
  function of the seed. It has the law of the table oracle with the induced table law
  (`seededRO_run`).
* **Budgeted run equality** (`RunWithin`): equality of the output law for every caller whose
  calls cost at most `q`. It passes through parallel pairs (`RunWithin.pair_left`,
  `RunWithin.pair_right`) and below a controller that transports the budget (`RunWithin.comp`).
  The pairs make the replacement work with open imports: the backend beside the replaced one
  (for instance the MLWE key world) is rearranged into the caller by `keepRight_run` or
  `keepLeft_run`, so no other table has to be bundled into a table-local machine.
* The single-backend replacements: a `2q`-wise independent family (`seededRO_within`), a family
  fooling functions of `2q` entries (`seededRO_within_dep`), and their polynomial instances
  `polyRO_within` and `sigmaRO_within` with `2q` coefficients per component, replace a uniform
  table for every caller with at most `q` calls.
-/
noncomputable section
namespace QromOT.BatchOT.FS.Seeded
open Cslib Cslib.Probability Finset
open scoped BigOperators

/-! ### Products of `k`-wise independent families -/

section Independence
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The density of a product event over independent coordinates is the product of densities. -/
theorem dens_filter_pi {D : ι → Type} [∀ i, Fintype (D i)] (p : ∀ i, D i → Prop)
    [∀ i, DecidablePred (p i)] :
    dens (univ.filter fun c : (∀ i, D i) => ∀ i, p i (c i)) = ∏ i, dens (univ.filter (p i)) := by
  have h : (univ.filter fun c : (∀ i, D i) => ∀ i, p i (c i)) =
      Fintype.piFinset fun i => univ.filter (p i) := by
    ext c
    simp [Fintype.mem_piFinset]
  rw [h]
  simp only [Finset.dens, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod]
  rw [Finset.prod_div_distrib]

/-- **A product of independent `k`-wise independent families is `k`-wise independent** into the
product of the value types. -/
theorem isKWise_pi {X : Type} {D Y : ι → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] {k : ℕ} {H : ∀ i, D i → X → Y i}
    (hH : ∀ i, IsKWiseIndependentHash k (H i)) :
    IsKWiseIndependentHash k (fun (c : ∀ i, D i) (x : X) (i : ι) => H i (c i) x) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    have h : (univ.filter fun c : (∀ i, D i) =>
        T.restrict (fun x i => H i (c i) x) = y) =
        univ.filter fun c => ∀ i, T.restrict (H i (c i)) = fun x => y x i := by
      ext c
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro hc i
        funext x
        exact congrFun (congrFun hc x) i
      · intro hc
        funext x i
        exact congrFun (hc i) x
    convert (h ▸ dens_filter_pi (fun i (ci : D i) => T.restrict (H i ci) = fun x => y x i)).trans
      (Finset.prod_congr rfl fun i _ => (hH i).dens_filter_restrict_eq hT (fun x => y x i)) using 1
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]

end Independence

/-! ### Polynomial hashes onto a finite value type -/

/-- **A polynomial hash onto `Y`**: components `i : ι`, each the polynomial hash over the finite
field `F i` of the encoding `enc i x`, followed by the onto additive map `out i`; the product of
the components is identified with `Y` by `digest`. With `k` coefficients per component the family
is `k`-wise independent (`PolyHash.independent`). -/
structure PolyHash (X Y : Type) where
  ι : Type
  [ιFintype : Fintype ι]
  [ιDecEq : DecidableEq ι]
  F : ι → Type
  [field : ∀ i, Field (F i)]
  [fFintype : ∀ i, Fintype (F i)]
  [fDecEq : ∀ i, DecidableEq (F i)]
  G : ι → Type
  [group : ∀ i, AddGroup (G i)]
  [gFintype : ∀ i, Fintype (G i)]
  [gDecEq : ∀ i, DecidableEq (G i)]
  enc : ∀ i, X ↪ F i
  out : ∀ i, F i →+ G i
  onto : ∀ i, Function.Surjective (out i)
  digest : ((i : ι) → G i) ≃ Y

attribute [instance] PolyHash.ιFintype PolyHash.ιDecEq PolyHash.field PolyHash.fFintype
  PolyHash.fDecEq PolyHash.group PolyHash.gFintype PolyHash.gDecEq

namespace PolyHash
variable {X Y : Type} (h : PolyHash X Y)

/-- A seed of `k` coefficients per component: `k` elements of the product ring `∏ i, F i`. -/
abbrev Seed (k : ℕ) := (i : h.ι) → Fin k → h.F i

/-- The hash of `x` under the seed `c`. -/
def hash {k : ℕ} (c : h.Seed k) (x : X) : Y :=
  h.digest fun i => h.out i (polynomialHash (c i) (h.enc i x))

/-- **The polynomial hash with `k` coefficients per component is `k`-wise independent.** -/
theorem independent [Fintype Y] [DecidableEq Y] (k : ℕ) :
    IsKWiseIndependentHash k (h.hash (k := k)) := by
  have hi (i : h.ι) : IsKWiseIndependentHash k
      (fun (ci : Fin k → h.F i) (x : X) => h.out i (polynomialHash ci (h.enc i x))) :=
    ((isKWiseIndependentHash_polynomialHash (F := h.F i) k).comp (h.enc i).injective
      ).comp_surjective_addMonoidHom (h.out i) (h.onto i)
  exact (isKWise_pi hi).map_equiv h.digest

/-- **A polynomial hash onto every finite nonempty value type exists**, with one component per
prime factor `p` of `|Y|`: the field `GF(p^m)` with `|X| < m`, and `out` the first `e_p`
coordinates in an `F_p`-basis, where `p^{e_p}` is the `p`-part of `|Y|`. -/
theorem nonempty (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] : Nonempty (PolyHash X Y) := by
  classical
  let n := Fintype.card Y
  have hn : n ≠ 0 := Fintype.card_ne_zero
  let ι := {p // p ∈ n.primeFactors}
  have hp (p : ι) : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have fact : ∀ p : ι, Fact p.1.Prime := fun p => ⟨hp p⟩
  let e (p : ι) : ℕ := n.factorization p.1
  let m (p : ι) : ℕ := Fintype.card X + e p + 1
  have hm (p : ι) : m p ≠ 0 := Nat.succ_ne_zero _
  let fin : ∀ p : ι, Fintype (GaloisField p.1 (m p)) := fun p => Fintype.ofFinite _
  have hcard (p : ι) : Fintype.card (GaloisField p.1 (m p)) = p.1 ^ m p := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p.1 (m p) (hm p)]
  have hle (p : ι) : Fintype.card X ≤ Fintype.card (GaloisField p.1 (m p)) := by
    rw [hcard]
    calc Fintype.card X ≤ m p := by simp only [m]; omega
      _ ≤ 2 ^ m p := (Nat.lt_two_pow_self).le
      _ ≤ p.1 ^ m p := Nat.pow_le_pow_left (hp p).two_le _
  have enc (p : ι) : Nonempty (X ↪ GaloisField p.1 (m p)) :=
    Function.Embedding.nonempty_of_card_le (hle p)
  have hem (p : ι) : e p ≤ m p := by simp only [m]; omega
  let b (p : ι) := Module.finBasisOfFinrankEq (ZMod p.1) (GaloisField p.1 (m p))
    (GaloisField.finrank p.1 (hm p))
  let out (p : ι) : GaloisField p.1 (m p) →+ (Fin (e p) → ZMod p.1) :=
    ((LinearMap.funLeft (ZMod p.1) (ZMod p.1) (Fin.castLE (hem p))).comp
      (b p).equivFun.toLinearMap).toAddMonoidHom
  have onto (p : ι) : Function.Surjective (out p) :=
    (Fin.castLE_injective (hem p)).surjective_comp_right.comp (b p).equivFun.surjective
  have hY : Fintype.card ((p : ι) → Fin (e p) → ZMod p.1) = Fintype.card Y := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  exact ⟨{ ι := ι,
            F := fun p => GaloisField p.1 (m p),
            G := fun p => Fin (e p) → ZMod p.1,
            enc := fun p => Classical.choice (enc p),
            out := out,
            onto := onto,
            digest := Fintype.equivOfCardEq hY }⟩

end PolyHash

/-! ### Dependent tables: functions of few entries are fooled -/

section Fooling
open Cslib.Quantum.TableRegister

/-- **A family of tables fools functions of `k` entries**: every function of the table that
depends on at most `k` entries has the same mean over the family as over the uniform table. For a
non-dependent table this follows from `k`-wise independence; for a dependent table over a sigma
type it follows from one `k`-wise independent family per component (`fools_sigma`). -/
def FoolsLocal {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
    (k : ℕ) {D : Type} [Fintype D] (H : D → Table Val) : Prop :=
  ∀ s : Finset X, s.card ≤ k → ∀ f : Table Val → ℂ,
    (∀ t u, (∀ x ∈ s, t x = u x) → f t = f u) → (𝔼 c, f (H c)) = 𝔼 t, f t

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- One family per component of a sigma type: the table at `⟨i, x⟩` is `H i (c i) x`. -/
def sigmaFamily {D : ι → Type} (H : ∀ i, D i → α i → β i) (c : ∀ i, D i) :
    (a : Σ i, α i) → β a.1 :=
  fun a => H a.1 (c a.1) a.2

/-- The entries of a finite set of sigma addresses with first component `i`. -/
abbrev slice (s : Finset (Σ i, α i)) (i : ι) : Finset (α i) :=
  s.preimage (Sigma.mk i) sigma_mk_injective.injOn

omit [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
theorem eq_sigma_slice (s : Finset (Σ i, α i)) : s = univ.sigma (slice s) := by
  ext ⟨i, x⟩
  simp [slice]

omit [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
theorem card_slice_le (s : Finset (Σ i, α i)) (i : ι) : (slice s i).card ≤ s.card := by
  conv_rhs => rw [eq_sigma_slice s]
  rw [card_sigma]
  exact Finset.single_le_sum (f := fun j => (slice s j).card) (fun _ _ => Nat.zero_le _)
    (mem_univ i)

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- The density of a joint value at a set of sigma addresses. -/
theorem dens_sigma {D : ι → Type} [∀ i, Fintype (D i)] {k : ℕ} {H : ∀ i, D i → α i → β i}
    (hH : ∀ i, IsKWiseIndependentHash k (H i)) {s : Finset (Σ i, α i)} (hs : s.card ≤ k)
    (y : (a : s) → β a.1.1) :
    dens (univ.filter fun c : (∀ i, D i) => (fun a : s => sigmaFamily H c a.1) = y) =
      (∏ a : s, (Fintype.card (β a.1.1) : ℚ≥0))⁻¹ := by
  classical
  let yi (i : ι) : slice s i → β i := fun x => y ⟨⟨i, x.1⟩, mem_preimage.1 x.2⟩
  have h : (univ.filter fun c : (∀ i, D i) => (fun a : s => sigmaFamily H c a.1) = y) =
      univ.filter fun c => ∀ i, (slice s i).restrict (H i (c i)) = yi i := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro hc i
      funext x
      exact congrFun hc ⟨⟨i, x.1⟩, mem_preimage.1 x.2⟩
    · intro hc
      funext a
      rcases a with ⟨⟨i, x⟩, ha⟩
      exact congrFun (hc i) ⟨x, mem_preimage.2 ha⟩
  rw [h, dens_filter_pi (fun i (ci : D i) => (slice s i).restrict (H i ci) = yi i)]
  rw [Finset.prod_congr rfl fun i _ =>
    (hH i).dens_filter_restrict_eq ((card_slice_le s i).trans hs) (yi i)]
  rw [Finset.prod_inv_distrib]
  congr 1
  rw [Finset.prod_coe_sort s (fun a => (Fintype.card (β a.1) : ℚ≥0))]
  conv_rhs => rw [eq_sigma_slice s]
  rw [Finset.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_const _).symm

omit [∀ i, Fintype (α i)] in
/-- The values at a set of at most `k` sigma addresses are uniform. -/
theorem expect_sigma {D : ι → Type} [∀ i, Fintype (D i)] {k : ℕ} {H : ∀ i, D i → α i → β i}
    (hH : ∀ i, IsKWiseIndependentHash k (H i)) {s : Finset (Σ i, α i)} (hs : s.card ≤ k)
    (g : ((a : s) → β a.1.1) → ℂ) :
    (𝔼 c : (∀ i, D i), g (fun a : s => sigmaFamily H c a.1)) = 𝔼 y, g y := by
  classical
  have hfib (c : ∀ i, D i) : g (fun a : s => sigmaFamily H c a.1) =
      ∑ y, (if (fun a : s => sigmaFamily H c a.1) = y then (1 : ℂ) else 0) * g y := by
    simp only [boole_mul, Fintype.sum_ite_eq]
  simp only [hfib]
  rw [expect_sum_comm]
  simp only [← expect_mul, Fintype.expect_boole, dens_sigma hH hs, NNRat.cast_inv,
    NNRat.cast_prod, NNRat.cast_natCast]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod, sum_div]
  exact sum_congr rfl fun y _ => by rw [inv_mul_eq_div]

/-- **One `k`-wise independent family per component fools every function of at most `k` entries of
the dependent table** over the sigma type. -/
theorem fools_sigma [∀ i, Nonempty (β i)] {D : ι → Type} [∀ i, Fintype (D i)] {k : ℕ}
    {H : ∀ i, D i → α i → β i} (hH : ∀ i, IsKWiseIndependentHash k (H i)) :
    FoolsLocal (Val := fun a : Σ i, α i => β a.1) k (sigmaFamily H) := by
  classical
  intro s hs f hf
  let t₀ : (a : Σ i, α i) → β a.1 := fun _ => Classical.ofNonempty
  let g : ((a : s) → β a.1.1) → ℂ := fun y => f fun a => if h : a ∈ s then y ⟨a, h⟩ else t₀ a
  have hg (t : (a : Σ i, α i) → β a.1) : f t = g fun a : s => t a.1 :=
    hf _ _ fun a ha => by simp only [ha, ↓reduceDIte]
  have h1 : (𝔼 c, f (sigmaFamily H c)) = 𝔼 y, g y :=
    (Finset.expect_congr rfl fun c _ => hg (sigmaFamily H c)).trans (expect_sigma hH hs g)
  have hid := expect_sigma (D := fun i => α i → β i) (H := fun i => id)
    (fun i => isKWiseIndependentHash_id k) hs g
  have h2 : (𝔼 t : ((a : Σ i, α i) → β a.1), f t) =
      𝔼 c : (∀ i, α i → β i), g (fun a : s => sigmaFamily (fun i => id) c a.1) :=
    Fintype.expect_equiv (Equiv.piCurry fun i (_ : α i) => β i) _ _ fun t =>
      (hg t).trans (by rfl)
  exact h1.trans (hid.symm.trans h2.symm)

end Fooling

/-! ### Adaptive replacement of a dependent table

The degree argument of `QromOT.PacketHash.Adaptive.seeded_run`, for tables `(x : X) → Val x`. An
amplitude of a table-local program gains at most one table entry per query or read, and the score
of the final measurement is quadratic in the amplitudes, so it is a sum of functions of at most
`2 q` entries. A family that fools such functions gives the output law of the uniform table. -/

section Dependent
open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair
variable {X : Type} {Val : X → Type}

/-- Finite sums of functions of the table, each of which depends on at most `d` entries. -/
private inductive DDegree (d : ℕ) : (Table Val → ℂ) → Prop
  | localTerm (s : Finset X) (hs : s.card ≤ d) (f : Table Val → ℂ)
      (hf : ∀ t u, (∀ x ∈ s, t x = u x) → f t = f u) : DDegree d f
  | add {f g} : DDegree d f → DDegree d g → DDegree d (fun t => f t + g t)

private theorem DDegree.const (d : ℕ) (z : ℂ) : DDegree (Val := Val) d (fun _ => z) :=
  .localTerm ∅ (by simp) _ fun _ _ _ => rfl

private theorem DDegree.mono {d e : ℕ} {f : Table Val → ℂ} (p : DDegree d f) (le : d ≤ e) :
    DDegree e f := by
  induction p with
  | localTerm s hs f hf => exact .localTerm s (hs.trans le) f hf
  | add _ _ ih jh => exact ih.add jh

private theorem DDegree.conj {d : ℕ} {f : Table Val → ℂ} (p : DDegree d f) :
    DDegree d (fun t => star (f t)) := by
  induction p with
  | localTerm s hs f hf => exact .localTerm s hs _ fun t u h => congrArg star (hf t u h)
  | add _ _ ih jh => simpa only [star_add] using ih.add jh

private theorem DDegree.mul {d e : ℕ} {f g : Table Val → ℂ} (p : DDegree d f) (r : DDegree e g) :
    DDegree (d+e) (fun t => f t * g t) := by
  classical
  induction p with
  | localTerm s hs f hf =>
    induction r with
    | localTerm u hu g hg =>
      exact .localTerm (s ∪ u) ((card_union_le _ _).trans (Nat.add_le_add hs hu)) _ fun T U h =>
        congrArg₂ (·*·) (hf T U fun x hx => h x (mem_union_left _ hx))
          (hg T U fun x hx => h x (mem_union_right _ hx))
    | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh

private theorem DDegree.sum {ι : Type} [Fintype ι] {d : ℕ} (f : ι → Table Val → ℂ)
    (p : ∀ i, DDegree d (f i)) : DDegree d (fun t => ∑ i, f i t) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using DDegree.const (Val := Val) d 0
  | insert i s hi ih => simpa only [sum_insert hi] using (p i).add ih

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (Val x)]

private theorem DDegree.expect {D : Type} [Fintype D] {d : ℕ} {H : D → Table Val}
    (ind : FoolsLocal d H) {f : Table Val → ℂ} (hf : DDegree d f) :
    (𝔼 c, f (H c)) = 𝔼 t, f t := by
  induction hf with
  | add _ _ ih jh => simp only [Finset.expect_add_distrib, ih, jh]
  | localTerm s hs f localEq => exact ind s hs f localEq

omit [DecidableEq X] [∀ x, Fintype (Val x)] in
private theorem gateDDegree {D : Type} [Fintype D] [DecidableEq D]
    {M : Table Val → Matrix D D ℂ} {A : Option X → Matrix D D ℂ}
    (hm : IsLocalKraus (fun (_ : Unit) t => M t) A) (i j : D) : DDegree 1 (fun t => M t i j) := by
  have eqn (t : Table Val) : M t i j = ∑ x, (M t * A x) i j := by
    rw [← Matrix.sum_apply, ← Finset.mul_sum, hm.sum_eq_one, Matrix.mul_one]
  simp only [eqn]
  apply DDegree.sum
  intro x
  cases x with
  | none =>
    exact .localTerm ∅ (by simp) _ fun t u _ =>
      congrArg (fun m : Matrix D D ℂ => m i j) (hm.local_none () t u)
  | some x =>
    exact .localTerm {x} (by simp) _ fun t u h =>
      congrArg (fun m : Matrix D D ℂ => m i j) (hm.local_some () x t u (h x (by simp)))

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (Val x)] in
private theorem applyDDegree {D : Type} [Fintype D] [DecidableEq D] {d e : ℕ}
    (M : Table Val → Matrix D D ℂ) (u : Table Val → EuclideanSpace ℂ D)
    (hm : ∀ i j, DDegree d (fun t => M t i j)) (hu : ∀ j, DDegree e (fun t => u t j)) (i : D) :
    DDegree (d+e) (fun t => ((M t).toEuclideanLin (u t)) i) := by
  exact DDegree.sum (fun j t => M t i j * u t j) fun j => (hm i j).mul (hu j)

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (Val x)] in
private theorem normDDegree {D : Type} [Fintype D] {d : ℕ} (u : Table Val → EuclideanSpace ℂ D)
    (hu : ∀ j, DDegree d (fun t => u t j)) :
    DDegree (d+d) (fun t => ((‖u t‖^2 : ℝ) : ℂ)) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow]
  convert DDegree.sum (fun j t => star (u t j) * u t j) (fun j => (hu j).conj.mul (hu j)) using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

variable [∀ x, DecidableEq (Val x)] {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

omit [DecidableEq X] in
private theorem scoreDDegree {q : ℕ} {p : Table Val → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := Val) Ref q p) (score : α → ℝ) (d : ℕ)
    (u : Table Val → EuclideanSpace ℂ (ClosedDev W Ref))
    (hu : ∀ j, DDegree d (fun t => u t j)) :
    DDegree (2*(q+d)) (fun t => (histMass (p t) (u t) score : ℂ)) := by
  classical
  induction hp generalizing d u with
  | pure a =>
    simp only [histMass_pure,Complex.ofReal_mul]
    exact ((DDegree.const 0 (score a)).mul (normDDegree u hu)).mono (by omega)
  | mono h _ ih => exact (ih d u hu).mono (by omega)
  | sample k cont _ ih =>
    simp only [histMass_sample,Complex.ofReal_sum,Complex.ofReal_mul]
    apply DDegree.sum
    intro i
    exact ((DDegree.const 0 _).mul (ih i d u hu)).mono (by omega)
  | same w U cont _ ih =>
    simp only [histMass_unitary]
    apply ih
    intro j
    exact (applyDDegree (fun _ => placedGate Ref w U) u
      (fun i l => DDegree.const 0 _) hu j).mono (by omega)
  | measure w cont _ ih =>
    simp only [histMass_measure,Complex.ofReal_sum]
    apply DDegree.sum
    intro x
    apply ih x
    intro j
    exact (applyDDegree (fun _ => placedOutcome Ref w x) u
      (fun i l => DDegree.const 0 _) hu j).mono (by omega)
  | query w U A hU cont _ ih =>
    simp only [histMass_unitary]
    apply DDegree.mono (ih (1+d) (fun t => (placedGate Ref w (U t)).toEuclideanLin (u t))
      (applyDDegree _ u (gateDDegree hU) hu))
    omega
  | read x cont _ ih =>
    have sel (y : Val x) : DDegree (Val := Val) 1 (fun t => if t x = y then 1 else 0) :=
      .localTerm {x} (by simp) _ fun t v h => by rw [h x (by simp)]
    have sum := DDegree.sum (fun y t => (if t x = y then (1:ℂ) else 0) *
      (histMass (cont y t) (u t) score : ℂ)) (fun y => (sel y).mul (ih y d u hu))
    simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true] using sum.mono
      (show 1 + 2*(_+d) ≤ 2*((_+1)+d) by omega)

/-- The expected score of a table-local program is the same under a family that fools functions
of `2 q` entries as under the uniform table. -/
theorem expected_histMass_dep {D : Type} [Fintype D] {q : ℕ}
    {p : Table Val → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := Val) Ref q p) {H : D → Table Val} (ind : FoolsLocal (2*q) H)
    (u : EuclideanSpace ℂ (ClosedDev W Ref)) (score : α → ℝ) :
    (𝔼 c, histMass (p (H c)) u score) = 𝔼 t : Table Val, histMass (p t) u score := by
  have hd := scoreDDegree hp score 0 (fun _ => u) (fun j => DDegree.const 0 (u j))
  simp only [Nat.add_zero] at hd
  have eqn := hd.expect ind
  apply Complex.ofReal_injective
  simpa [Finset.expect,Complex.real_smul] using eqn

/-- **Adaptive replacement for a dependent table.** A family of tables that fools functions of
`2 q` entries gives the output law of the uniform table to every table-local program with `q`
queries and reads, from every initial mixed state entangled with an untouched reference. -/
theorem seeded_run_dep [∀ x, Nonempty (Val x)] [Fintype α] {D : Type} [Fintype D] [Nonempty D]
    {q : ℕ} {p : Table Val → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := Val) Ref q p) {H : D → Table Val} (ind : FoolsLocal (2*q) H)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbComp.uniform D).eval.bind
        (fun c => (ProbOracleComp.runWith (closedHandler W) (p (H c)) ρ).map Prod.fst) =
      (ProbComp.uniform (Table Val)).eval.bind
        (fun t => (ProbOracleComp.runWith (closedHandler W) (p t) ρ).map Prod.fst) := by
  classical
  obtain ⟨w,ψ,hn,mix⟩ := map_fst_runWith_closedHandler_eq_bind_pure ρ
  simp_rw [mix]
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext i
  ext a
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have he := expected_histMass_dep hp ind (ψ i) (fun x => if a = x then 1 else 0)
  simp only [histMass_eq_sum_runWith _ _ (hn i),ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ,ite_true] at he
  have avg {I : Type} [Fintype I] [Nonempty I] (v : I → PMF α) :
      (((ProbComp.uniform I).eval.bind v) a).toReal = 𝔼 j, (v j a).toReal := by
    simp only [ProbComp.eval_uniform, PMF.bind_apply,tsum_fintype,
      Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [ENNReal.toReal_sum]
    · simp [Finset.expect,Finset.mul_sum,ENNReal.toReal_mul,NNRat.smul_def]
    · intro j _
      exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)
  rw [avg,avg]
  exact he

end Dependent

/-- **Replacing the table law of a table-local machine by a fooling family**, the dependent
version of `QromOT.PacketHash.Adaptive.run_reinit_seeded`: if the initial law draws the table
`H c` of a uniform seed `c`, independently of the rest, and `H` fools functions of `2 q` entries,
every caller whose calls cost at most `q` has the law it has against the uniform table. -/
theorem run_reinit_fools {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type}
    [∀ x, Fintype (Val x)] [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]
    {O ιE : Type} [Cslib.Crypto.Protocols.UC.Quantum.Wires O] {LE Rp : ιE → Type} {β : Type}
    [Fintype β]
    {M : Cslib.Crypto.Protocols.UC.Quantum.QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
    {Rest : Type} {e : M.State ≃ Cslib.Quantum.TableRegister.Table Val × Rest} {μ : PMF Rest}
    {cost : ιE → ℕ} (hM : M.HandlerTableLocal Rest e μ cost) {D : Type} [Fintype D] [Nonempty D]
    {q : ℕ} {H : D → Cslib.Quantum.TableRegister.Table Val} (ind : FoolsLocal (2*q) H)
    (init : ProbComp M.State)
    (hinit : init.eval = (ProbComp.uniform D).eval.bind fun c => μ.map fun r => e.symm (H c, r))
    {WZ : Type} [Cslib.Crypto.Protocols.UC.Quantum.Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref]
    {Z : ProbOracleComp (Cslib.Crypto.Protocols.UC.Quantum.QPorts WZ LE Rp) β}
    (hZ : OracleComp.IsCostBounded (Cslib.Crypto.Protocols.UC.Quantum.portCost cost) Z q)
    (ρ : Cslib.Quantum.DeviceState (Cslib.Crypto.Protocols.UC.Quantum.Wires.card WZ) Ref Unit) :
    (QromOT.PacketHash.Adaptive.reinit M init).run Z ρ = M.run Z ρ := by
  refine QromOT.PacketHash.Adaptive.run_reinit_of_fools hM ((ProbComp.uniform D).eval.map H)
    init ?_ hZ ρ ?_
  · rw [hinit, PMF.bind_map]
    rfl
  · intro p hp
    rw [PMF.bind_map]
    have h := seeded_run_dep hp ind
      (Cslib.Crypto.Protocols.UC.Quantum.zeroExtend ρ (Cslib.Crypto.Protocols.UC.Quantum.Wires.card O))
    rw [ProbComp.eval_uniform (Cslib.Quantum.TableRegister.Table Val)] at h
    exact h

/-! ### Seeded table backends -/

section Backends
open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open Cslib.Quantum.PurifiedOracle Cslib.Quantum.CompressedOracle

variable {X : Type} [Fintype X] [DecidableEq X] (V : X → Type) [∀ x, Fintype (V x)]
  [∀ x, Nonempty (V x)] [∀ x, DecidableEq (V x)] {a w : ℕ}
  (addr : (Fin a → Bool) → Option X) (enc : (x : X) → V x ↪ (Fin w → Bool))

/-- **A seeded table backend**: its classical state is a seed `d`, drawn by `sample` at
initialization, and it answers as the table oracle with the table `H d`, for coherent queries
and classical reads alike. -/
abbrev seededRO {D : Type} (sample : ProbComp D) (H : D → Table V) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (Port.Lend (X := X) a w) (Port.Reply V) where
  State := D
  init := sample
  handle
    | .query S => fun d => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + w,
        Function.Embedding.inr, .unitary (xorGate (typedTableAnswer enc (routedAddr addr S) (H d)))⟩))
        fun _ => pure ((), d)
    | .read x => fun d => pure (H d x, d)

omit [∀ x, DecidableEq (V x)] in
/-- The seeded backend has the law of the table oracle whose table is drawn as `H` of a sampled
seed. -/
theorem seededRO_run {D : Type} (sample : ProbComp D) (H : D → Table V) :
    QMachine.RunEq (seededRO V addr enc sample H)
      (QromOT.PacketHash.Adaptive.reinit (TableRO V addr enc) (H <$> sample)) := by
  intro W Ref α _ _ _ Y ψ
  apply QMachine.run_eq_of_map _ _ H _ _ Y ψ
  · exact ProbComp.eval_map _ _
  · intro q d
    cases q <;> rfl

omit [∀ x, DecidableEq (V x)] in
/-- **The table oracle is table-local**, with no rest and one query or read per call. -/
theorem tableRO_local :
    (TableRO V addr enc).HandlerTableLocal (Val := V) PUnit (Equiv.prodPUnit _).symm (PMF.pure ())
      (fun _ => 1) where
  init := by
    rw [ProbComp.eval_uniform]
    simp only [PMF.pure_map, Equiv.symm_symm, Equiv.prodPUnit_apply]
    exact (PMF.bind_pure _).symm
  handle := by
    rintro (S | x) r
    · exact .query (q := 0) Function.Embedding.inr
        (fun T => xorGate (typedTableAnswer enc (routedAddr addr S) T))
        (addrProj (b := w) (routedAddr addr S))
        (isLocalKraus_xorGate_decode (routedAddr addr S) (fun x v => enc x v) (fun _ _ => false)
          (fun T => typedTableAnswer enc (routedAddr addr S) T)
          fun T s => by
            unfold typedTableAnswer
            cases routedAddr addr S s <;> rfl)
        (fun T _ => pure ((), T)) (.ret _ ⟨(), (), fun _ => rfl⟩)
    · exact .read (q := 0) x (fun v T => pure (v, T)) fun v => .ret _ ⟨v, (), fun _ => rfl⟩

end Backends

/-! ### Budgeted run equality

`RunWithin M N c q`: the closed machines `M` and `N` give the same output law to every caller
whose calls cost at most `q` under the port cost `c`. A replacement by a seeded backend holds
only within a budget, so it is carried to the composed test by the following steps: a pair with
an untouched backend beside it (`pair_left`, `pair_right`), a controller above it that transports
the budget (`comp`), and exact run equalities around it (`of_runEq`, `trans`). -/

section Within
open Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded IsCostBoundedPot)

/-- Every program costs nothing under a cost that vanishes. -/
theorem isCostBounded_of_zero {ι β : Type} {spec : ι → Type} {cost : ι → ℕ}
    (hc : ∀ i, cost i = 0) (p : OracleComp spec β) : IsCostBounded cost p 0 := by
  induction p using PFunctor.FreeM.rec with
  | pure a => exact .pure a 0
  | liftBind q cont ih =>
    have h := IsCostBounded.liftBind q cont 0 ih
    rw [hc q] at h
    exact h

/-- A closed program run on embedded wires calls no port. -/
theorem free_deviceAt {U W ι β : Type} {L E : ι → Type} (e : U ↪ W) (c : ι → ℕ)
    (p : ProbOracleComp (ClosedPorts U) β) :
    IsCostBounded (portCost (LE := L) (WZ := W) c)
      (ProbOracleComp.simulate (deviceAt (L := L) (E := E) e) p) 0 := by
  have hc : portCost (LE := L) (WZ := W) c =
      Sum.elim (fun _ => 0) (fun x => portCost (LE := L) (WZ := W) c (.inr x)) := by
    funext x
    rcases x with _ | _ <;> rfl
  rw [hc]
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) ?_ ?_
  · rintro (op | ⟨i, _⟩)
    · exact OracleComp.IsCostBounded.query _
    · exact i.elim
  · exact isCostBounded_of_zero (fun i => by rcases i with _ | _ <;> rfl) p

variable {OA OB ιA ιB : Type} {LA EA : ιA → Type} {LB EB : ιB → Type}

/-- **The budget below `keepRight`**: calls of the left ports are forwarded one for one and the
kept backend calls nothing, so a caller whose calls of the left ports cost at most `q` is linked
into a program whose calls cost at most `q`. -/
theorem keepRight_link {W α : Type} (B : QMachine.Parallel.Closed OB LB EB) (c : ιA → ℕ)
    {Z : ProbOracleComp (QPorts W (Sum.elim LA LB) (EA ⊕ₒ EB)) α} {q : ℕ}
    (hZ : IsCostBounded (portCost (Sum.elim c fun _ => 0)) Z q) :
    IsCostBounded (portCost (LE := LA) (WZ := W ⊕ OB) c)
      (((QMachine.Parallel.keepRight B LA EA).host W).link Z) q := by
  have h := QMachine.isCostBounded_host_link_of_pot (QMachine.Parallel.keepRight B LA EA) W
    (c := Sum.elim c fun _ => 0) (cI := c) (fun _ => 0) 0 (fun _ => le_rfl) ?_ hZ
  · simpa using h
  · rintro (i | j) s
    · exact (IsCostBoundedPot.of_isCostBounded (m := 0)
        ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _) fun _ => le_rfl).mono
          (by simp [portCost])
    · exact (IsCostBoundedPot.of_isCostBounded (m := 0)
        (free_deviceAt (L := LA) (E := EA) _ c _) fun _ => le_rfl)

/-- **The budget below `keepLeft`**, as `keepRight_link`. -/
theorem keepLeft_link {W α : Type} (A : QMachine.Parallel.Closed OA LA EA) (c : ιB → ℕ)
    {Z : ProbOracleComp (QPorts W (Sum.elim LA LB) (EA ⊕ₒ EB)) α} {q : ℕ}
    (hZ : IsCostBounded (portCost (Sum.elim (fun _ => 0) c)) Z q) :
    IsCostBounded (portCost (LE := LB) (WZ := W ⊕ OA) c)
      (((QMachine.Parallel.keepLeft A LB EB).host W).link Z) q := by
  have h := QMachine.isCostBounded_host_link_of_pot (QMachine.Parallel.keepLeft A LB EB) W
    (c := Sum.elim (fun _ => 0) c) (cI := c) (fun _ => 0) 0 (fun _ => le_rfl) ?_ hZ
  · simpa using h
  · rintro (i | j) s
    · exact (IsCostBoundedPot.of_isCostBounded (m := 0)
        (free_deviceAt (L := LB) (E := EB) _ c _) fun _ => le_rfl)
    · exact (IsCostBoundedPot.of_isCostBounded (m := 0)
        ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _) fun _ => le_rfl).mono
          (by simp [portCost])

end Within

section RunWithin
open Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum QMachine.Parallel
open OracleComp (IsCostBounded)

/-- **Budgeted run equality**: `M` and `N` give the same output law to every caller whose calls
cost at most `q` under the port cost `c`, from every initial state of its wires entangled with
any reference. -/
def RunWithin {O O' ι : Type} [Wires O] [Wires O'] {L S : ι → Type} (M : Closed O L S)
    (N : Closed O' L S) (c : ι → ℕ) (q : ℕ) : Prop :=
  ∀ (W Ref α : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype α]
    (Z : ProbOracleComp (QPorts W L S) α), IsCostBounded (portCost c) Z q →
    ∀ ρ : DeviceState (Wires.card W) Ref Unit, M.run Z ρ = N.run Z ρ

namespace RunWithin
variable {O O' O'' ι : Type} [Wires O] [Wires O'] [Wires O''] {L S : ι → Type}
  {M : Closed O L S} {N : Closed O' L S} {K : Closed O'' L S} {c : ι → ℕ} {q : ℕ}

theorem of_runEq (h : QMachine.RunEq M N) : RunWithin M N c q := fun _ _ _ _ _ _ _ Z _ ρ => h Z ρ

theorem trans (h : RunWithin M N c q) (h' : RunWithin N K c q) : RunWithin M K c q :=
  fun W Ref α _ _ _ _ Z hZ ρ => (h W Ref α Z hZ ρ).trans (h' W Ref α Z hZ ρ)

theorem symm (h : RunWithin M N c q) : RunWithin N M c q :=
  fun W Ref α _ _ _ _ Z hZ ρ => (h W Ref α Z hZ ρ).symm

/-- **Below a controller**: if the controller links every caller within budget `n` into a program
within budget `q`, a replacement within `q` below it is a replacement within `n` above it. -/
theorem comp {OA ιE : Type} [Wires OA] {LE E : ιE → Type} (A : QMachine OA L S LE E)
    {cE : ιE → ℕ} {n : ℕ} (h : RunWithin M N c q)
    (hA : ∀ {W α : Type} (Z : ProbOracleComp (QPorts W LE E) α), IsCostBounded (portCost cE) Z n →
      IsCostBounded (portCost (LE := L) (WZ := W ⊕ OA) c) ((A.host W).link Z) q) :
    RunWithin (A.comp M) (A.comp N) cE n := by
  intro W Ref α _ _ _ _ Z hZ ρ
  rw [QMachine.run_comp, QMachine.run_comp]
  exact h _ _ _ _ (hA Z hZ) _

/-- **Replacing the left backend of a pair**, with the calls of the right backend free. -/
theorem pair_left {OB ιB : Type} [Wires OB] {LB EB : ιB → Type} (B : Closed OB LB EB)
    (h : RunWithin M N c q) : RunWithin (pair M B) (pair N B) (Sum.elim c fun _ => 0) q := by
  intro W Ref α _ _ _ _ Z hZ ρ
  exact (keepRight_run M B Z ρ).symm.trans <|
    ((comp (keepRight B L S) h fun Z hZ => keepRight_link B c hZ) W Ref α Z hZ ρ).trans
      (keepRight_run N B Z ρ)

/-- **Replacing the right backend of a pair**, with the calls of the left backend free. -/
theorem pair_right {OA ιA : Type} [Wires OA] {LA EA : ιA → Type} (A : Closed OA LA EA)
    (h : RunWithin M N c q) : RunWithin (pair A M) (pair A N) (Sum.elim (fun _ => 0) c) q := by
  intro W Ref α _ _ _ _ Z hZ ρ
  exact (keepLeft_run A M Z ρ).symm.trans <|
    ((comp (keepLeft A L S) h fun Z hZ => keepLeft_link A c hZ) W Ref α Z hZ ρ).trans
      (keepLeft_run A N Z ρ)

end RunWithin

end RunWithin

/-! ### Single-backend replacements -/

section Replace
open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
open QromOT.PacketHash.Adaptive (reinit run_reinit_seeded)

variable {X : Type} [Fintype X] [DecidableEq X] {a w : ℕ} (addr : (Fin a → Bool) → Option X)

/-- **A `2q`-wise independent family replaces a uniform table** (values of one type) for every
caller with at most `q` calls of the backend. -/
theorem seededRO_within {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (enc : (x : X) → Y ↪ (Fin w → Bool)) {D : Type} [Fintype D] [Nonempty D] {q : ℕ}
    {H : D → X → Y} (ind : IsKWiseIndependentHash (2 * q) H) :
    RunWithin (seededRO (fun _ => Y) addr enc (ProbComp.uniform D) H)
      (TableRO (fun _ => Y) addr enc) (fun _ => 1) q := by
  intro W Ref α _ _ _ _ Z hZ ρ
  refine (seededRO_run (fun _ => Y) addr enc (ProbComp.uniform D) H Z ρ).trans ?_
  refine run_reinit_seeded (tableRO_local (fun _ => Y) addr enc) ind _ ?_ hZ ρ
  rw [ProbComp.eval_map]
  simp only [PMF.pure_map, Equiv.symm_symm, Equiv.prodPUnit_apply]
  exact (PMF.bind_pure_comp _ _).symm

/-- **A family that fools functions of `2q` entries replaces a uniform dependent table** for every
caller with at most `q` calls of the backend. -/
theorem seededRO_within_dep {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    [∀ x, DecidableEq (V x)] (enc : (x : X) → V x ↪ (Fin w → Bool)) {D : Type} [Fintype D]
    [Nonempty D] {q : ℕ} {H : D → Table V} (ind : FoolsLocal (2 * q) H) :
    RunWithin (seededRO V addr enc (ProbComp.uniform D) H) (TableRO V addr enc) (fun _ => 1) q := by
  intro W Ref α _ _ _ _ Z hZ ρ
  refine (seededRO_run V addr enc (ProbComp.uniform D) H Z ρ).trans ?_
  refine run_reinit_fools (tableRO_local V addr enc) ind _ ?_ hZ ρ
  rw [ProbComp.eval_map]
  simp only [PMF.pure_map, Equiv.symm_symm, Equiv.prodPUnit_apply]
  exact (PMF.bind_pure_comp _ _).symm

/-- The backend of a polynomial hash with `k` coefficients per component. -/
abbrev polyRO {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (h : PolyHash X Y)
    (enc : (x : X) → Y ↪ (Fin w → Bool)) (k : ℕ) :=
  seededRO (fun _ => Y) addr enc (ProbComp.uniform (h.Seed k)) h.hash

/-- **The polynomial-hash backend with `2q` coefficients per component replaces the uniform
table** within `q` calls. -/
theorem polyRO_within {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (h : PolyHash X Y)
    (enc : (x : X) → Y ↪ (Fin w → Bool)) (q : ℕ) :
    RunWithin (polyRO addr h enc (2 * q)) (TableRO (fun _ => Y) addr enc) (fun _ => 1) q :=
  seededRO_within addr enc (h.independent (2 * q))

end Replace

section ReplaceSigma
open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] {a w : ℕ}
  (addr : (Fin a → Bool) → Option (Σ i, α i))

/-- The dependent backend of the main table: one polynomial hash per component, with `k`
coefficients per field component each. -/
abbrev sigmaRO (hm : ∀ i, PolyHash (α i) (β i)) [∀ x : Σ i, α i, DecidableEq (β x.1)]
    [∀ x : Σ i, α i, Nonempty (β x.1)] (enc : (x : Σ i, α i) → β x.1 ↪ (Fin w → Bool)) (k : ℕ) :=
  seededRO (fun x : Σ i, α i => β x.1) addr enc (ProbComp.uniform (∀ i, (hm i).Seed k))
    (sigmaFamily fun i => (hm i).hash)

/-- **The dependent polynomial-hash backend with `2q` coefficients per component replaces the
uniform dependent table** within `q` calls. -/
theorem sigmaRO_within (hm : ∀ i, PolyHash (α i) (β i)) [∀ x : Σ i, α i, DecidableEq (β x.1)]
    [∀ x : Σ i, α i, Nonempty (β x.1)] (enc : (x : Σ i, α i) → β x.1 ↪ (Fin w → Bool)) (q : ℕ) :
    RunWithin (sigmaRO addr hm enc (2 * q)) (TableRO (fun x : Σ i, α i => β x.1) addr enc)
      (fun _ => 1) q := by
  have deq (i : ι) : DecidableEq (β i) := Classical.decEq _
  have ne (i : ι) : Nonempty (β i) := ⟨(hm i).digest fun _ => 0⟩
  have hf := fools_sigma (D := fun i => (hm i).Seed (2 * q))
    (H := fun i => (hm i).hash) fun i => (hm i).independent (2 * q)
  exact seededRO_within_dep (D := ∀ i, (hm i).Seed (2 * q)) addr enc hf

end ReplaceSigma

end QromOT.BatchOT.FS.Seeded
