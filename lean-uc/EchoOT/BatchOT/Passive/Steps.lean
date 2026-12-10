module

public import EchoOT.BatchOT.Passive.Games
public import EchoOT.BatchOT.Model.Sound
public import EchoOT.BatchOT.Model.Cuts

/-!
# Properties of the instance and the hidden cells (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Steps.lean`, lines 66–134: `HonestFormat`,
`BothTails`, `OutOnto`, `OutOntoOfSound`, `hiddenCell`, `hiddenCells`, `HiddenCover`,
`UniformProgram`. The loss terms, the step statements and their composition (the old execution
model) are not vendored. `RowHiding` is the copy `EchoOT.BatchOTq.Receiver.Rows.RowHiding`.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive

open Finset
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)
open scoped BigOperators

variable (P : Params)


/-- **(A1) Honest ciphertexts pass the public format check.** Not a field of `Params.Sound`;
without it an honest receiver may reject an honest packet, and passive correctness fails. At
`batch169`, `formatValid` is constantly `true`, so this is `fun _ _ _ _ _ _ => rfl`. -/
def HonestFormat : Prop :=
  ∀ (A : P.RowPub) (DU : P.SharedPub) (k : ZMod 2 → P.Key) (μ : ZMod 2 → P.L)
    (D : ZMod 2 → P.Offset) (e : P.EncCoins), P.formatValid (P.encrypt A DU k μ D e) = true

/-- **(A2) Both tails replaced leave no label.** Not a field of `RowHiding`, which only says
that one replaced tail removes the label of that branch (`replace_label`). At `rowHiding169`
(`Receiver/Hiding169.lean`) `replaceTail h` overwrites the tail component of branch `h`, so the
doubly replaced row is `(head, v0, v1)`, and the head of `RowCipher.rowCt` does not involve the
labels. -/
def BothTails (H : RowHiding P) : Prop :=
  ∀ (A : P.RowPub) (DU : P.SharedPub) (k : ZMod 2 → P.Key) (μ μ' : ZMod 2 → P.L)
    (D : ZMod 2 → P.Offset) (e : P.EncCoins) (v0 v1 : H.Tail),
    hideTails H (P.encrypt A DU k μ D e) v0 v1 = hideTails H (P.encrypt A DU k μ' D e) v0 v1

/-- The output map is onto for every seed: `b ↦ B b` is surjective. In particular every row of
`B` is nonzero. -/
def OutOnto : Prop :=
  ∀ ab : P.OutSeed, Function.Surjective fun b : P.Row → ZMod 2 => fun j => dot (P.outRow ab j) b

/-- **(A3)** `OutOnto` from `Params.Sound`: by `Params.Sound.outRow_eq`, `dot (outRow ab j) b` is
coordinate `j` of `OutputMap.B blk proj α β (b ∘ rowSplit.symm)`, and `OutputMap.B_surjective`. -/
def OutOntoOfSound : Prop := P.Sound → OutOnto P

/-! ### Auxiliary lemmas still to be proved -/

/-- Whether address `a` is a hidden cell for the nonce `n = (r, Δ₀)`, at check-expansion value
`cv`, tweak `Γ`, packet salt `η`, seed `ρ`, output salt `ζ` and output-map seed `ab`: a bit tag
`H_bit(η, ρ, j, v, λ_v(aⱼᵀ r))` with difference `Δ₀ + Γ`, except slot `0` of a zero column (its
input `0` is public), or an output hash `H_out(ζ, j, s, λ_s((B r)ⱼ))`. -/
def hiddenCell (cv : P.CheckVal) (Γ : P.L) (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt)
    (ab : P.OutSeed) (n : (P.Row → P.L) × {Δ : P.L // P.π Δ = 1}) : P.Addr → Bool
  | ⟨.bit, (η', ρ', j, v, x)⟩ =>
    decide (η' = η ∧ ρ' = ρ ∧ ¬ (P.column cv j = 0 ∧ v = 0) ∧
      x = lam P.π (n.2.1 + Γ) v (mix (P.column cv j) n.1))
  | ⟨.out, (ζ', j, s, x)⟩ =>
    decide (ζ' = ζ ∧ x = lam P.π (n.2.1 + Γ) s (mix (P.outRow ab j) n.1))
  | _ => false

/-- The hidden cells of the nonce `n`. -/
def hiddenCells (cv : P.CheckVal) (Γ : P.L) (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt)
    (ab : P.OutSeed) (n : (P.Row → P.L) × {Δ : P.L // P.π Δ = 1}) : Finset P.Addr :=
  univ.filter fun a => hiddenCell P cv Γ η ρ ζ ab n a = true

/-- **(A4) Cover bound of the hidden cells.** Every address is a hidden cell for at most
`|Row → L|` nonces `(r, Δ₀)`. Proof: a bit cell `(η, ρ, j, v, x)` with `aⱼ ≠ 0` needs
`aⱼᵀ r = x` or `aⱼᵀ r = x - Δ₀ - Γ`; as `r ↦ aⱼᵀ r` is onto `L` with fibres `|L|^{|Row|-1}`, at
most `2 |L|^{|Row|-1} |{π = 1}| ≤ |L|^{|Row|}` nonces (`π` is linear, so `2 |{π = 1}| ≤ |L|`); on
a zero column only slot `1` is hidden, with input `Δ₀ + Γ`: at most `|L|^{|Row|}` nonces; an output
cell likewise, as every row of `B` is nonzero (`OutOnto`). Used by `StepOracle` with
`program_gap_pi`, `κ = |Row → L|`, `|N| = |Row → L| · |{π = 1}|`. -/
def HiddenCover : Prop :=
  OutOnto P → ∀ (cv : P.CheckVal) (Γ : P.L) (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt)
    (ab : P.OutSeed) (a : P.Addr),
    (univ.filter fun n => a ∈ hiddenCells P cv Γ η ρ ζ ab n).card ≤ Fintype.card (P.Row → P.L)

/-- **(A5) Prescribing both keys uniformly is a change of variables.** For every flight 1, the
table with the four address cells of every row prescribed to uniform pads and uniform keys is a
uniform table: the two `H` cells of row `i` are at fixed addresses and receive
`z_{i,a} + d_{i,1-a}`, the two `F` cells are at `z_{i,a}` (located from the `H` value) and
receive `K i a - tᵢ`; each prescribed table has `|Pad|^{2N} |Key|^{2N}` preimages. Used by
`StepIdeal` (the analogue of `CorruptSender.expect_programFirst` with both keys uniform). -/
def UniformProgram : Prop :=
  ∀ (f1 : P.Flight1) (g : P.Table → ℝ),
    (𝔼 T : P.Table, 𝔼 z : P.Row → ZMod 2 → P.Pad, 𝔼 K : P.Row → ZMod 2 → P.Key,
      g (programFirst T f1 z K)) = 𝔼 T : P.Table, g T

end EchoOT.BatchOT.Passive
