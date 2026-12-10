module

public import EchoOT.BatchOT.Passive.Sim

/-!
# Labels and packets of the passive games (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Games.lean`, lines 112–121 and 131–151:
`honestLabels`, `trueLabels`, `correction`, `tailPacket`, `tailPacket_empty`, `pi_delta`. The
coins `PCoins`, the views and the games (the old execution model) are not vendored.
`Receiver.RowHiding` is written `RowHiding` (the copy `EchoOT.BatchOTq.Receiver.Rows.RowHiding`).
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive

open Finset
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-- The honest plaintexts `rᵢ + a Δ₀`. -/
def honestLabels (s : SendCoins P) : P.Row → ZMod 2 → P.L := fun i a => s.r i + a • s.Δ₀.1

/-- The labels the receiver holds when every decryption is correct: `rᵢ + bᵢ Δ`. -/
def trueLabels (s : SendCoins P) (b : P.Row → ZMod 2) (Δ : P.L) : P.Row → P.L :=
  fun i => s.r i + b i • Δ

/-- The correction of a receiver with choice `σ`, output-map seed `ab` and labels `lab`. -/
def correction (σ : P.Choice) (ab : P.OutSeed) (lab : P.Row → P.L) : Fin P.n → ZMod 2 :=
  fun j => σ j + P.π (mix (P.outRow ab j) lab)


/-- The packet with plaintexts `μ`, keys opened from flight 1 on `T`, and both tails of the rows
in `R` replaced by the tails `tl`. -/
def tailPacket (H : RowHiding P) (R : Finset P.Row) (T : P.Table) (s : SendCoins P)
    (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L) (tl : P.Row → ZMod 2 → H.Tail) : P.Packet :=
  (s.η, s.D₀, s.D₁, fun i =>
    let ct := P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (μ i) (P.offset s.D₀ s.D₁)
      (s.enc i)
    if i ∈ R then hideTails H ct (tl i 0) (tl i 1) else ct)

/-- With no row replaced, `tailPacket` of the honest plaintexts is the honest packet. -/
theorem tailPacket_empty (H : RowHiding P) (T : P.Table) (s : SendCoins P)
    (f1 : P.Flight1) (tl : P.Row → ZMod 2 → H.Tail) :
    tailPacket H ∅ T s f1 (honestLabels s) tl = Sender.packet T s f1 := by
  simp only [tailPacket, Sender.packet, Finset.notMem_empty, ite_false]
  rfl

/-- The hidden difference is odd: `π (Δ₀ + Γ) = 1`. -/
theorem pi_delta (T : P.Table) (s : SendCoins P) (ρ : P.Seed) :
    P.π (Sender.delta T s ρ) = 1 := by
  simp only [Sender.delta, Params.Table.gamma, map_add, s.Δ₀.2, P.tweak_even, add_zero]

end EchoOT.BatchOT.Passive
