module

public import QromOT.Algebra.Sender.Steps

/-!
# The three bad events at the decision

These predicates specify the events charged in the statistical decision bound.
-/

@[expose] public section

namespace QromOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators

section Events

variable {P : Params}

/-- Some effective difference of packet `L` vanishes. -/
def ZeroEv (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet) : Prop :=
  ∃ i, diff V k L i = 0

/-- Some pair of raw choices that needs separation escapes it. -/
def SepEv (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet) : Prop :=
  ∃ b b', NeedsSeparation P.π (diff V k L) b b' ∧
    ¬ Separated P.π (P.column V.checkVal) V.bit (zeroLabel V k L) (diff V k L) b b'

/-- The raw choice `b` passes and the output map of seed `ab` fails on the passing set. -/
def RankEv (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) : Prop :=
  Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) b ∧
    RankFail (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) (P.outRow ab)

/-- The zero-difference event at the extracted packet. -/
def ZeroAt (Tl : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (e : Option P.Packet) : Prop :=
  ∃ L, e = some L ∧ ZeroEv (Tl.viewAt L.1 ρ) k L

/-- The separation event at the extracted packet. -/
def SepAt (Tl : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (e : Option P.Packet) : Prop :=
  ∃ L, e = some L ∧ SepEv (Tl.viewAt L.1 ρ) k L

/-- Rank failure at the opened packet, with no zero difference and every needed pair
separated. -/
def RankAt (Tl : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (m4 : Option P.Flight4) : Prop :=
  ∃ f4, m4 = some f4 ∧ ¬ ZeroEv (Tl.viewAt f4.1.1 ρ) k f4.1 ∧
    ¬ SepEv (Tl.viewAt f4.1.1 ρ) k f4.1 ∧ RankEv (Tl.viewAt f4.1.1 ρ) k f4 b ab


end Events

end QromOT.BatchOT.CorruptSender.Proofs
