module

public import EchoOT.BatchOT.Sender.Sim
public import EchoOT.BatchOT.Model.Cuts
public import EchoOT.BatchOT.PassingSet

/-!
# The pure parts of the hybrid games of the corrupt-sender proof

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Games.lean` (see `VENDORED.md`): the receiver
back ends (`Back`, `honestState`, `honestBack`, `simAccept`, `simBack`, `mixedBack`), the coins
`SimCoins`, the statistical bad event (`RankFail`, `StatBad`, `badAt`), `hashRead`,
`SimCoins.table` and `withSetup`. These are pure functions of the tables and the coins; everything
built on `Stage`, `Extraction.Client` or `SenderAdversary` (the direct and client forms, the games,
the reduction) is dropped. One edit: `simBack.out` selects with `fun j => pairs j (σ j)` in place
of `Ideal.select pairs σ` of `Model/Ideal.lean`, which is not vendored (the two are equal by
definition). Statements and proofs are otherwise unchanged; the source's module docstring is
replaced by this one.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender

open Finset
open scoped BigOperators

variable {P : Params}

/-! ### The receiver after flight 4 -/

variable (P) in
/-- The receiver's flight 5 and output, as functions of the extracted packet `e` (`none` in
classical games), flights 2 and 4, and the packet-hash value `y` read at the opened packet. -/
structure Back where
  f5 : Option P.Packet → Option P.Flight2 → Option P.Flight4 → BitVec P.wb → Option P.Flight5
  out : Option P.Packet → Option P.Flight2 → Option P.Flight4 → BitVec P.wb →
    Option P.Flight6 → Option P.Output

/-- The honest receiver's state after flight 4 with the hash value `y` in place of a read. With
`consistent`, a valid opening other than the extracted packet is also rejected. -/
def honestState (T : P.Table) (c : RecvCoins P) (consistent : Bool) (e : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb) : Option (P.Row → P.L) :=
  match m2, m4 with
  | some h, some f4 =>
    if (decide (y = h) && formatsOk f4.1 && Receiver.checksPass T c c.ρ f4 &&
        (!consistent || decide (e = some f4.1))) = true
    then some (Receiver.labels T c c.ρ f4.1) else none
  | _, _ => none

/-- The honest receiver on late table `T`. -/
def honestBack (T : P.Table) (c : RecvCoins P) (σ : P.Choice) (consistent : Bool) : Back P where
  f5 e m2 m4 y := Receiver.flight5 c σ (honestState T c consistent e m2 m4 y)
  out e m2 m4 y m6 := Receiver.output T c σ (honestState T c consistent e m2 m4 y) m6

/-! ### Coins of the time-zero games -/

variable (P) in
/-- The coins of `game3` onwards: flight-1 nonce, raw choice, key coins of both branches of every
row, check seed, output-map seed, and the simulator's correction. -/
structure SimCoins where
  n : FirstNonce P
  b : P.Row → ZMod 2
  k : P.Row × ZMod 2 → P.KeyCoins
  ρ : P.Seed
  ab : P.OutSeed
  u : Fin P.n → ZMod 2

variable (P) in
/-- Expectation over `SimCoins`: uniform except the key coins (independent `keyLaw` draws). -/
noncomputable def SimCoins.average (f : SimCoins P → ℝ) : ℝ :=
  𝔼 n : FirstNonce P, 𝔼 b : P.Row → ZMod 2, averagePi P.keyLaw fun k =>
    𝔼 ρ : P.Seed, 𝔼 ab : P.OutSeed, 𝔼 u : Fin P.n → ZMod 2, f ⟨n, b, k, ρ, ab, u⟩

/-- Both honest keys of every row, on the setup of `T`. -/
def SimCoins.keys (s : SimCoins P) (T : P.Table) : P.Row → ZMod 2 → P.Key :=
  fun i a => P.pubKey (T.setup i) (s.k (i, a))

/-- Both key coins of every row, curried. -/
def SimCoins.coins (s : SimCoins P) : P.Row → ZMod 2 → P.KeyCoins := fun i a => s.k (i, a)

/-- The honest receiver's coins: its secret on row `i` is the one of branch `bᵢ`. -/
def SimCoins.recv (s : SimCoins P) : RecvCoins P :=
  ⟨s.b, fun i => s.k (i, s.b i), fun _ => 0, fun _ => 0, s.ρ, s.ab⟩

/-! ### The simulator's decision as a receiver back end -/

/-- The simulator's acceptance (digest, formats, honest tag checks with its own `b`; with
`consistent`, also equality with the extracted packet), on late table `T`. -/
def simAccept (T : P.Table) (s : SimCoins P) (consistent : Bool) (e : Option P.Packet)
    (m2 : Option P.Flight2) (m4 : Option P.Flight4) (y : BitVec P.wb) : Bool :=
  match m2, m4 with
  | some h, some f4 =>
    decide (y = h) && formatsOk f4.1 && passes (T.viewAt f4.1.1 s.ρ) s.coins f4 s.b &&
      (!consistent || decide (e = some f4.1))
  | _, _ => false

/-- The simulator's flight 5 (`(α, β)` and the uniform `u` of the coins) and the ideal output
(the selection by `σ` from both effective messages), on late table `T`. -/
def simBack (cfg : SimConfig P) (T : P.Table) (s : SimCoins P) (σ : P.Choice)
    (consistent : Bool) : Back P where
  f5 e m2 m4 y := if simAccept T s consistent e m2 m4 y = true then some (s.ab, s.u) else none
  out e m2 m4 y m6 :=
    match m4, m6 with
    | some f4, some f6 =>
      if simAccept T s consistent e m2 m4 y = true then
        let V := T.viewAt f4.1.1 s.ρ
        some ((fun pairs : P.Pairs => fun j => pairs j (σ j))
          (simPairs (T.out f6.1) ((findClass cfg V s.coins f4 s.b).getD 0)
            (outLabel V s.coins f4 s.b s.ab) s.u f6.2))
      else none
    | _, _ => none

/-! ### The statistical bad event -/

/-- The passing set `{b | Passes b}` is not mapped onto `𝔽₂ⁿ` by `B` along its directions:
some passing `bstar` and some `v` such that no passing shift `w` of `bstar` has `B w = v`. -/
def RankFail (a : P.Check → P.Row → ZMod 2) (g : P.Check → ZMod 2 → P.L → ZMod 2)
    (tags : P.Check → ZMod 2 → ZMod 2) (c0 D : P.Row → P.L) (B : Fin P.n → P.Row → ZMod 2) :
    Prop :=
  ∃ bstar, Passes P.π a g tags c0 D bstar ∧ ∃ v : Fin P.n → ZMod 2,
    ∀ w, Passes P.π a g tags c0 D (bstar + w) → (fun j => dot (B j) w) ≠ v

/-- The events charged to `d_aff`, for the opened packet of `f4`, the view `V` of the table
after flight 4 and the output-map seed `ab`: a zero effective difference, a pair of raw choices
that needs separation and escapes it, or rank failure. -/
def StatBad (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) (ab : P.OutSeed) :
    Prop :=
  (∃ i, diff V k f4.1 i = 0) ∨
    (∃ b b', NeedsSeparation P.π (diff V k f4.1) b b' ∧
      ¬ Separated P.π (P.column V.checkVal) V.bit (zeroLabel V k f4.1) (diff V k f4.1) b b') ∨
    RankFail (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) (P.outRow ab)

/-- `StatBad` at the opened packet, on late table `T`. -/
def badAt (T : P.Table) (s : SimCoins P) (m4 : Option P.Flight4) : Prop :=
  match m4 with
  | some f4 => StatBad (T.viewAt f4.1.1 s.ρ) s.coins f4 s.ab
  | none => False

open Classical in
/-- The receiver of `game6`: the simulator's back end (consistent) on bad histories, the honest
consistent receiver otherwise. -/
noncomputable def mixedBack (cfg : SimConfig P) (σ : P.Choice) (T : P.Table) (s : SimCoins P) :
    Back P where
  f5 e m2 m4 y := if badAt T s m4 then (simBack cfg T s σ true).f5 e m2 m4 y
    else (honestBack T s.recv σ true).f5 e m2 m4 y
  out e m2 m4 y m6 := if badAt T s m4 then (simBack cfg T s σ true).out e m2 m4 y m6
    else (honestBack T s.recv σ true).out e m2 m4 y m6


/-! ### The direct form -/

/-- The packet-hash value the receiver reads: at the opened packet when a digest and an
opening arrived, else a dummy (no read). -/
def hashRead (Hb : P.BindTable) (m2 : Option P.Flight2) (m4 : Option P.Flight4) :
    BitVec P.wb :=
  match m2, m4 with
  | some _, some f4 => Hb f4.1
  | _, _ => 0

/-! ### Game templates -/

/-- The flight-1 table: both honest keys prescribed in the four cells of every row. -/
def SimCoins.table (s : SimCoins P) (T : P.Table) : P.Table :=
  programFirst T (firstFlight s.n) (firstPads s.n) (s.keys T)

/-! ### The lattice reduction -/

/-- Replace the row setup entries of `T` by `Arow`. -/
def withSetup (T : P.Table) (Arow : P.Row → P.RowPub) : P.Table
  | ⟨.setupRow, i⟩ => Arow i
  | a => T a

end EchoOT.BatchOT.CorruptSender
