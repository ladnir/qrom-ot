module

public import QromOT.Security.Receiver.Bind.Shadow
public import QromOT.Security.Receiver.Bind.Opening
public import QromOT.Security.Receiver.Bind.Tweak

/-!
# Steps 1–3 composed: `W₀` → the tweak world

`W₀` → (step 1, `2 Qb/√|Salt|`) → `Wsh` = (step 2a, exact) `WopA` → (step 2, `2 Qb/√|Salt|`) →
`Wop` = (step 3, exact) `Wtw`. For every program `Y` on the routed interface of `W₀` whose coherent
packet-hash queries are at most `Qb` on every path,

  `|Pr[W₀.run Y ρ ∈ S] − Pr[Wtw.run Y ρ ∈ S]| ≤ 4 Qb / √|Salt|`   (`bind_chain`).

## What the tweak world records

`Wtw P encS = bindWorld P true (initOp P encS)`; its state is `BState P`:

* `T`: the main table, uniform, never changed; available throughout.
* flight 1: the sender's phase is `wait3 f1` from the (first effective) flight 1 until flight 4;
  from flight 4 on the phase is `wait5 (f4, Δ)` and flight 1 is no longer in the state. The
  corrupted receiver's last injected flight is `rOut`.
* the coins `snd.coins`: before flight 4, `Δ₀` holds the uniform odd `Δ`; at flight 4 it is replaced
  by `Δ + Γ(T, ρ)` (`coinsAt3`), and `Δ` is kept in the phase `wait5 (f4, Δ)`.
* `Hb`: the packet hash `K` (uniform), programmed at flight 4 to `update K L h`; `dig = some h`
  (the uniform digest coin) before flight 4, `none` after; `pre = none` throughout.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Bind

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params) [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Steps 1, 2a, 2 and 3**: `W₀` and the tweak world give every program on the routed interface,
from every state of its wires, probabilities within `4 Qb / √|Salt|` on every event, where `Qb`
bounds its coherent packet-hash queries. -/
theorem bind_chain (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qb : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((W₀ P encS).run Y ρ).toOuterMeasure S).toReal -
      (((Wtw P encS).run Y ρ).toOuterMeasure S).toReal| ≤
      4 * Qb / √(Fintype.card P.Salt) := by
  have h1 := step1 P encS Y hQ ρ S
  have h2 := step2 P encS Y hQ ρ S
  rw [step2a P encS Y ρ] at h1
  rw [step3 P encS Y ρ] at h2
  have h4 : (4 : ℝ) * Qb / √(Fintype.card P.Salt) =
      2 * Qb / √(Fintype.card P.Salt) + 2 * Qb / √(Fintype.card P.Salt) := by ring
  rw [h4]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end QromOT.BatchOTq.Receiver.Bind
