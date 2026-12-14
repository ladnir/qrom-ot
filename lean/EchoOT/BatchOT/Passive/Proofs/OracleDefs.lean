module

public import EchoOT.BatchOT.Passive.Steps

/-!
# The embedding at the hidden cells (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Proofs/Oracle.lean`, lines 40–44 (`Nonce`) and
248–279 (`embP`, `embT`, `readW`, `readY`): the definitions only, which the initial law of the
passive hybrid machine needs (knob `emb`). The read lemmas (`embP_not_mem` and after), the cover
bound and the oracle step are left to the round that ports step 5.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive.Proofs

open Finset

namespace Oracle

variable {P : Params}


variable (P) in
/-- The nonce of the oracle step: the raw labels and the odd difference. -/
abbrev Nonce := (P.Row → P.L) × {Δ : P.L // P.π Δ = 1}


/-- Write the bits `W j v` and the pads `Y j s` into the hidden cells of the nonce `n`. -/
def embP (cv : P.CheckVal) (Γ : P.L) (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed)
    (n : Nonce P) (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M) (T : P.Table) :
    P.Table
  | ⟨.bit, (η', ρ', j, v, x)⟩ =>
    if η' = η ∧ ρ' = ρ ∧ ¬ (P.column cv j = 0 ∧ v = 0) ∧
        x = lam P.π (n.2.1 + Γ) v (mix (P.column cv j) n.1) then W j v
    else T ⟨.bit, (η', ρ', j, v, x)⟩
  | ⟨.out, (ζ', j, s, x)⟩ =>
    if ζ' = ζ ∧ x = lam P.π (n.2.1 + Γ) s (mix (P.outRow ab j) n.1) then Y j s
    else T ⟨.out, (ζ', j, s, x)⟩
  | a => T a

/-- `embP` with the check expansion and the tweak read from the table itself. -/
def embT (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed) (n : Nonce P)
    (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M) (T : P.Table) : P.Table :=
  embP (T.checkExp ρ) (T.gamma ρ) η ρ ζ ab n W Y T

/-- Read back the hidden tag cells (the other slots keep `W`). -/
def readW (η : P.Salt) (ρ : P.Seed) (n : Nonce P) (T : P.Table)
    (W : P.Check → ZMod 2 → ZMod 2) : P.Check → ZMod 2 → ZMod 2 := fun j v =>
  if ¬ (P.column (T.checkExp ρ) j = 0 ∧ v = 0) then
    T.bit η ρ j v (lam P.π (n.2.1 + T.gamma ρ) v (mix (P.column (T.checkExp ρ) j) n.1))
  else W j v

/-- Read back the hidden output cells. -/
def readY (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed) (n : Nonce P) (T : P.Table) :
    Fin P.n → ZMod 2 → P.M := fun j s =>
  T.out ζ j s (lam P.π (n.2.1 + T.gamma ρ) s (mix (P.outRow ab j) n.1))

variable (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed) (n : Nonce P)
  (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M)

end Oracle

end EchoOT.BatchOT.Passive.Proofs
