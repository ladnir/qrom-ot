module

public import EchoOT.BatchOT.Sender.Games

/-!
# The statistical hypotheses and marks of the corrupt-sender proof

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Steps.lean` (see `VENDORED.md`): the three
bounds of the statistical step (`ZeroBound`, `SepBound`, `RankBound`), the `SenderExtract` facts
used by step 7 (`CorrectionUniform`, `OutputViaCorrection`, `ExtractFacts`), and the two marks
(`inconsistentMark` of steps 5 and 8, `step6Mark` of step 6). They are statements about the pure
functions of `Sender/Games.lean`. The loss terms, the auxiliary statements A1–A9 and the step
statements, all about `SenderAdversary` and the old games, are dropped. Statements unchanged; the
source's module docstring is replaced by this one.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender

open Finset
open scoped BigOperators

variable (P : Params)

/-! ### Hypotheses of the statistical step -/

open Classical in
/-- A zero effective difference: for every vector of pre-tweak differences `D0`, a uniform tweak
expansion value makes some `D0 i + Γ` vanish with probability at most `pz` (profile:
`169 · 2⁻²⁷¹`, from `Separation.zero_difference` and `Params.Sound.tweakEquiv`). -/
def ZeroBound (pz : ℝ) : Prop :=
  ∀ D0 : P.Row → P.L,
    (𝔼 tv : P.TweakVal, if ∃ i, D0 i + P.tweak tv = 0 then (1 : ℝ) else 0) ≤ pz

open Classical in
/-- An unseparated pair: for all effective labels `c0, D`, a uniform check-expansion value and a
uniform tag oracle leave some pair that needs separation unseparated with probability at most
`ps` (profile: `C(2¹⁶⁹, 2) (7/8)¹⁹⁸⁵`, from `Separation.all_pairs_separated` and
`Params.Sound.column_eq`). -/
def SepBound (ps : ℝ) : Prop :=
  ∀ c0 D : P.Row → P.L,
    (𝔼 cv : P.CheckVal, 𝔼 g : P.Check → ZMod 2 → P.L → ZMod 2,
      if ∃ b b', NeedsSeparation P.π D b b' ∧ ¬ Separated P.π (P.column cv) g c0 D b b'
      then (1 : ℝ) else 0) ≤ ps

open Classical in
/-- Acceptance with rank failure: whenever no difference is zero and every pair that needs
separation is separated, a uniform raw choice passes and a uniform output-map seed fails to map
the passing directions onto `𝔽₂ⁿ` with joint probability at most `pr` (profile: `2⁻⁴¹`, from
`PassingSet.passing_affine`, `OutputMap.rank_loss` and `Params.Sound.outRow_eq`). -/
def RankBound (pr : ℝ) : Prop :=
  ∀ (c0 D : P.Row → P.L) (a : P.Check → P.Row → ZMod 2) (g : P.Check → ZMod 2 → P.L → ZMod 2)
    (tags : P.Check → ZMod 2 → ZMod 2),
    (∀ i, D i ≠ 0) → (∀ b b', NeedsSeparation P.π D b b' → Separated P.π a g c0 D b b') →
    (𝔼 b : P.Row → ZMod 2, 𝔼 ab : P.OutSeed,
      if Passes P.π a g tags c0 D b ∧ RankFail a g tags c0 D (P.outRow ab)
      then (1 : ℝ) else 0) ≤ pr

/-! ### The facts of `SenderExtract` used by step 7

Restated here in this file's vocabulary (`SenderExtract` is not imported). -/

/-- (`SenderExtract.correction_uniform`) Under a uniform passing shift `w ∈ K` of `bstar`, the
correction `σ + π (B c (bstar + w))` is uniform for every `σ`, when `K` lives on one odd class
and `B` maps `K` onto `𝔽₂ⁿ`. -/
def CorrectionUniform : Prop :=
  ∀ {L ι : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype ι] {n : ℕ}
    (π : L →ₗ[ZMod 2] ZMod 2) (c0 D : ι → L) (B : Fin n → ι → ZMod 2) (bstar : ι → ZMod 2)
    (Dstar : L) (K : Submodule (ZMod 2) (ι → ZMod 2)) [Fintype K],
    (∀ w ∈ K, ∀ i, w i ≠ 0 → D i = Dstar) → π Dstar = 1 →
    Function.Surjective (fun w : K => fun j => dot (B j) (w : ι → ZMod 2)) →
    ∀ σ v : Fin n → ZMod 2,
      (univ.filter fun w : K =>
        (fun j => σ j + π (mix (B j) (eff c0 D (bstar + w)))) = v).card * 2 ^ n =
        Fintype.card K

/-- (`SenderExtract.receiver_output_eq`) The receiver's output at position `j` is the
effective message of slot `σ j`, computed from the correction and `ystar = B c(bstar)`. -/
def OutputViaCorrection : Prop :=
  ∀ {L ι M : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype ι] [AddCommGroup M] {n : ℕ}
    (π : L →ₗ[ZMod 2] ZMod 2) (c0 D : ι → L) (B : Fin n → ι → ZMod 2) (bstar : ι → ZMod 2)
    (Dstar : L) (K : Submodule (ZMod 2) (ι → ZMod 2)) (Hout : Fin n → ZMod 2 → L → M)
    (Y : Fin n → ZMod 2 → M),
    (∀ w ∈ K, ∀ i, w i ≠ 0 → D i = Dstar) → π Dstar = 1 →
    ∀ w ∈ K, ∀ (σ : Fin n → ZMod 2) (j : Fin n),
      Y j (σ j) + Hout j (σ j + (σ j + π (mix (B j) (eff c0 D (bstar + w)))))
          (mix (B j) (eff c0 D (bstar + w))) =
        Y j (σ j) + Hout j (σ j + (σ j + π (mix (B j) (eff c0 D (bstar + w)))))
          (lam π Dstar (σ j + (σ j + π (mix (B j) (eff c0 D (bstar + w)))))
            (mix (B j) (eff c0 D bstar)))

/-- The two `SenderExtract` facts. -/
def ExtractFacts : Prop := CorrectionUniform ∧ OutputViaCorrection

/-! ### The marks of steps 5, 6 and 8 -/


/-- The mark of steps 5 and 8: a valid digest read at an opening other than the extracted
packet. -/
def inconsistentMark (e : Option P.Packet) (m2 : Option P.Flight2) (m4 : Option P.Flight4)
    (y : BitVec P.wb) : Prop :=
  ∃ h f4, m2 = some h ∧ m4 = some f4 ∧ y = h ∧ e ≠ some f4.1

/-- The mark of step 6: the honest consistent receiver accepts, and the history is
statistically bad. -/
def step6Mark (T : P.Table) (s : SimCoins P) (e : Option P.Packet) (m2 : Option P.Flight2)
    (m4 : Option P.Flight4) (y : BitVec P.wb) : Prop :=
  (honestState T s.recv true e m2 m4 y).isSome = true ∧ badAt T s m4

end EchoOT.BatchOT.CorruptSender
