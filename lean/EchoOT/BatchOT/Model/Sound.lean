module

public import EchoOT.BatchOT.Model.Honest
public import EchoOT.BatchOT.Separation
public import EchoOT.BatchOT.OutputMap

/-!
# Properties of the abstract primitives

`Params.Sound P` collects, as fields, the properties of the abstract maps of `Params` that the
finished modules need and that a concrete instance supplies. Each is stated in the form of the
hypotheses of those modules:

* `pi_surjective`: `π` is onto, so some label is odd (`Separation.card_ker`, `PassingSet`);
* `pad_two`: pads have exponent 2 (`Params.openKey_hideKey`, `key_programFirst`);
* `tweakEquiv`, `tweak_eq`: the tweak expansion is a bijection onto `ker π`, so a uniform
  expansion value gives a uniform tweak;
* `checkWords`, `pack`, `points`, `column_eq`: the check columns are the columns
  `Separation.col pack points β j` of a uniform word vector `β`, with an injective packing and
  injective points (`Separation.pair_escape`, `Separation.all_pairs_separated`);
* The seeded output map is onto and has a rank-loss count for every affine subspace.
* `decFail`, `dec_correct`: honest decryption of the receiver's branch fails, over a uniform
  setup, uniform offsets and honest key and encryption coins, with probability at most
  `decFail`, for every choice of branches, labels and opposite keys.
-/

@[expose] public section

namespace EchoOT.BatchOT

open scoped BigOperators

open scoped Classical in
/-- Linear properties used by the OT proof for a uniform output-map seed. -/
structure OutputFamily (n s : ℕ) (Seed : Type) [Fintype Seed] where
  map : Seed → (Fin n ⊕ Fin s → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  onto : ∀ a, Function.Surjective (map a)
  rank : ∀ (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ},
    Module.finrank (ZMod 2) K + d = n + s → ∀ x₀ : Fin n ⊕ Fin s → ZMod 2,
    (Finset.univ.filter fun t : (Fin n ⊕ Fin s → ZMod 2) × Seed =>
      t.1 - x₀ ∈ K ∧ ¬Function.Surjective ((map t.2).domRestrict K)).card * 2^d * 2^s ≤
      (2^d - 1) * 2^(n+s) * Fintype.card Seed

/-- The two-coefficient output map used by both 128-OT profiles. -/
noncomputable def OutputFamily.pair {E : Type} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {n s : ℕ}
    (blk : (Fin n → ZMod 2) →ₗ[ZMod 2] E × E)
    (proj : E →ₗ[ZMod 2] (Fin s → ZMod 2)) (hb : Function.Injective blk)
    (hp : Function.Surjective proj) : OutputFamily n s (E × E) where
  map a := OutputMap.B blk proj a.1 a.2
  onto a := OutputMap.B_surjective blk proj a.1 a.2
  rank K _ hd x₀ := by
    simpa only [Fintype.card_prod, pow_two] using OutputMap.rank_loss blk proj hb hp K hd x₀

/-- Properties of the abstract primitives supplied by a concrete instance. -/
structure Params.Sound (P : Params) where
  /-- The public bit is onto. -/
  pi_surjective : Function.Surjective P.π
  /-- Pads have exponent 2. -/
  pad_two : ∀ x : P.Pad, x + x = 0
  /-- The tweak expansion is a bijection onto `ker π`. -/
  tweakEquiv : P.TweakVal ≃ LinearMap.ker P.π
  tweak_eq : ∀ g, P.tweak g = (tweakEquiv g : P.L)
  /-- The check field (`GF(2⁶⁴)`). -/
  F : Type
  [checkField : Field F]
  [checkFieldFintype : Fintype F]
  [checkFieldDecEq : DecidableEq F]
  [checkFieldAlgebra : Algebra (ZMod 2) F]
  /-- Number of packed field elements (3). -/
  k : ℕ
  /-- Number of checks (1989). -/
  m : ℕ
  checkEquiv : P.Check ≃ Fin m
  /-- Packing of a row vector into `k` field elements (trace-dual basis). -/
  pack : (P.Row → ZMod 2) →ₗ[ZMod 2] (Fin k → F)
  pack_injective : Function.Injective pack
  /-- Evaluation points `tⱼ`. -/
  points : Fin m → F
  points_injective : Function.Injective points
  /-- The check expansion value is a uniform vector of words. -/
  checkWords : P.CheckVal ≃ (Fin m → F)
  column_eq : ∀ g j, P.column g j = Separation.col pack points (checkWords g) (checkEquiv j)
  /-- Number of non-identity columns of `B` (41). -/
  s : ℕ
  rowSplit : P.Row ≃ Fin P.n ⊕ Fin s
  output : OutputFamily P.n s P.OutSeed
  outRow_eq : ∀ ab j i, P.outRow ab j i = output.map ab (Pi.single (rowSplit i) 1) j
  /-- The failure probability of honest batch decryption. -/
  decFail : ℝ
  dec_correct : ∀ (b : P.Row → ZMod 2) (μ : P.Row → ZMod 2 → P.L) (other : P.Row → P.Key),
    (𝔼 A : P.Row → P.RowPub, 𝔼 DU : P.SharedPub, 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
      averagePi P.keyLaw fun kc => averagePi P.encLaw fun ec =>
        if ∃ i, P.dec DU (P.secret (kc i))
            (P.encrypt (A i) DU (fun a => if a = b i then P.pubKey (A i) (kc i) else other i)
              (μ i) (P.offset D₀ D₁) (ec i)) (b i) (P.offset D₀ D₁ (b i)) ≠ μ i (b i)
        then (1 : ℝ) else 0) ≤ decFail

attribute [instance] Params.Sound.checkField Params.Sound.checkFieldFintype
  Params.Sound.checkFieldDecEq Params.Sound.checkFieldAlgebra

end EchoOT.BatchOT
