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
* `rowSplit`, `blk`, `proj`, `outSeedEquiv`, `outRow_eq`: the rows of `B` are those of
  `OutputMap.B blk proj α β = [I | U]` on a split `Row ≃ Fin n ⊕ Fin s`, with `blk` injective
  and `proj` onto (`OutputMap.B_surjective`, `OutputMap.rank_loss`);
* `decFail`, `dec_correct`: honest decryption of the receiver's branch fails, over a uniform
  setup, uniform offsets and honest key and encryption coins, with probability at most
  `decFail`, for every choice of branches, labels and opposite keys.
-/

@[expose] public section

namespace EchoOT.BatchOT

open scoped BigOperators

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
  /-- The output-map field. -/
  E : Type
  [outField : Field E]
  [outFieldFintype : Fintype E]
  [outFieldAlgebra : Algebra (ZMod 2) E]
  /-- The two blocks of a vector of `𝔽₂ⁿ`. -/
  blk : (Fin P.n → ZMod 2) →ₗ[ZMod 2] E × E
  blk_injective : Function.Injective blk
  /-- The projection `P : E → 𝔽₂ˢ`. -/
  proj : E →ₗ[ZMod 2] (Fin s → ZMod 2)
  proj_surjective : Function.Surjective proj
  outSeedEquiv : P.OutSeed ≃ E × E
  outRow_eq : ∀ ab j i, P.outRow ab j i =
    OutputMap.B blk proj (outSeedEquiv ab).1 (outSeedEquiv ab).2 (Pi.single (rowSplit i) 1) j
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
  Params.Sound.checkFieldDecEq Params.Sound.checkFieldAlgebra Params.Sound.outField
  Params.Sound.outFieldFintype Params.Sound.outFieldAlgebra

end EchoOT.BatchOT
