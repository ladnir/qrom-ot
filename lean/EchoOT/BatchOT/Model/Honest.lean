module

public import EchoOT.BatchOT.Model.Oracle
public import EchoOT.BatchOT.Average

/-!
# The six flights and the honest parties

Each flight is a typed tuple. Its type is its public range, so a value of the type passes the
range and canonical-form checks except for the row ciphertexts, whose check is
`Params.formatValid`. A message is carried as an `Option`: `none` is a missing or invalid
message, and also what an honest party sends after it has aborted. Every later flight of an
aborted run is `none`, while the adversary and the final test keep running.

The honest receiver and sender are explicit classical algorithms, one function per flight.
Their coins are drawn once by `RecvCoins.average` and `SendCoins.average`. They read the main
table `T` and the packet-hash table `Hb` classically at the flight where the paper reads it, and
carry what they need to later flights in an explicit state.
-/

@[expose] public section

namespace EchoOT.BatchOT

open Finset
open scoped BigOperators

variable (P : Params)

namespace Params

/-- Flight 1, `R → S`: `(tᵢ, dᵢ₀, dᵢ₁)` for each row. -/
abbrev Flight1 := P.Row → P.Key × (ZMod 2 → P.Pad)
/-- Flight 2, `S → R`: the packet digest `h`. -/
abbrev Flight2 := BitVec P.wb
/-- Flight 3, `R → S`: the check seed `ρ`. -/
abbrev Flight3 := P.Seed
/-- Flight 4, `S → R`: the packet `L` and the tags `T_{j,v}`. -/
abbrev Flight4 := P.Packet × (P.Check → ZMod 2 → ZMod 2)
/-- Flight 5, `R → S`: the output-map seed `(α, β)` and the correction `u`. -/
abbrev Flight5 := P.OutSeed × (Fin P.n → ZMod 2)
/-- Flight 6, `S → R`: the output salt `ζ` and the ordered pairs `Y_{j,h'}`. -/
abbrev Flight6 := P.OutSalt × (Fin P.n → ZMod 2 → P.M)

/-- The receiver's choice `σ`. -/
abbrev Choice := Fin P.n → ZMod 2
/-- The sender's message pairs `M_{j,v}`. -/
abbrev Pairs := Fin P.n → ZMod 2 → P.M
/-- The receiver's output. -/
abbrev Output := Fin P.n → P.M

end Params

/-- The public transcript. Flights not yet sent are `none`. -/
structure Transcript where
  f1 : Option P.Flight1 := none
  f2 : Option P.Flight2 := none
  f3 : Option P.Flight3 := none
  f4 : Option P.Flight4 := none
  f5 : Option P.Flight5 := none
  f6 : Option P.Flight6 := none

/-! ### The honest receiver -/

/-- The receiver's coins: raw choice `b`, key-generation coins, pads `zᵢ, dᵢ`, check seed `ρ`,
output-map seed `(α, β)`. -/
structure RecvCoins where
  b : P.Row → ZMod 2
  key : P.Row → P.KeyCoins
  z : P.Row → P.Pad
  d : P.Row → P.Pad
  ρ : P.Seed
  ab : P.OutSeed

/-- Expectation over the receiver's coins: uniform except the key coins, which are independent
draws from `keyLaw`. -/
noncomputable def RecvCoins.average (f : RecvCoins P → ℝ) : ℝ :=
  𝔼 b : P.Row → ZMod 2, averagePi P.keyLaw fun key => 𝔼 z : P.Row → P.Pad,
    𝔼 d : P.Row → P.Pad, 𝔼 ρ : P.Seed, 𝔼 ab : P.OutSeed, f ⟨b, key, z, d, ρ, ab⟩

namespace Receiver

variable {P}

/-- The public key of row `i` on the hidden branch: `Aᵢ sᵢ + eᵢ` (reads the row setup). -/
def key (T : P.Table) (c : RecvCoins P) (i : P.Row) : P.Key := P.pubKey (T.setup i) (c.key i)

/-- Flight 1. Reads `Aᵢ`, `F_{i,bᵢ}(zᵢ)` and `H_{i,bᵢ}(tᵢ, dᵢ)`. -/
def flight1 (T : P.Table) (c : RecvCoins P) : P.Flight1 := fun i =>
  P.hideKey (fun a z => T.addrF i a z) (fun a t d => T.addrH i a t d) (c.b i) (key T c i)
    (c.z i) (c.d i)

/-- Flight 3: the seed, after a digest was received. -/
def flight3 (c : RecvCoins P) (m2 : Option P.Flight2) : Option P.Flight3 :=
  m2.map fun _ => c.ρ

/-- The receiver's labels `cᵢ = Dec(sᵢ, Uᵢ, V_{i,bᵢ}, D_{bᵢ}) + bᵢ Γ`. Reads `D_U` and the tweak. -/
def labels (T : P.Table) (c : RecvCoins P) (ρ : P.Seed) (L : P.Packet) : P.Row → P.L := fun i =>
  P.dec T.shared (P.secret (c.key i)) (L.2.2.2 i) (c.b i) (P.offset L.2.1 L.2.2.1 (c.b i)) +
    c.b i • T.gamma ρ

/-- The tag checks `T_{j,vⱼ} = H_bit(η, ρ, j, vⱼ, xⱼ)` with `xⱼ = aⱼᵀ c`. Reads the check
expansion and one bit tag per check. -/
def checksPass (T : P.Table) (c : RecvCoins P) (ρ : P.Seed) (f4 : P.Flight4) : Bool :=
  decide (∀ j, (f4.2 j (P.π (mix (T.columns ρ j) (labels T c ρ f4.1)))) =
    T.bit f4.1.1 ρ j (P.π (mix (T.columns ρ j) (labels T c ρ f4.1)))
      (mix (T.columns ρ j) (labels T c ρ f4.1)))

/-- All flight-4 checks: the digest (one packet-hash read), the public format of every row
ciphertext, and the tags. -/
def accepts (T : P.Table) (Hb : P.BindTable) (c : RecvCoins P) (h : P.Flight2)
    (f4 : P.Flight4) : Bool :=
  decide (Hb f4.1 = h) && decide (∀ i, P.formatValid (f4.1.2.2.2 i) = true) &&
    checksPass T c c.ρ f4

/-- The receiver's state after flight 4: its labels, or `none` after an abort. -/
def onFlight4 (T : P.Table) (Hb : P.BindTable) (c : RecvCoins P) (m2 : Option P.Flight2)
    (m4 : Option P.Flight4) : Option (P.Row → P.L) :=
  match m2, m4 with
  | some h, some f4 => if accepts T Hb c h f4 then some (labels T c c.ρ f4.1) else none
  | _, _ => none

/-- Flight 5: `(α, β)` and `u = σ + π(B c)`. -/
def flight5 (c : RecvCoins P) (σ : P.Choice) (st : Option (P.Row → P.L)) : Option P.Flight5 :=
  st.map fun lab => (c.ab, fun j => σ j + P.π (mix (P.outRow c.ab j) lab))

/-- The receiver's output `Y_{j,σⱼ} + H_out(ζ, j, σⱼ + uⱼ, (B c)ⱼ)`. Reads one output hash per
position. -/
def output (T : P.Table) (c : RecvCoins P) (σ : P.Choice) (st : Option (P.Row → P.L))
    (m6 : Option P.Flight6) : Option P.Output :=
  match st, m6 with
  | some lab, some f6 => some fun j =>
      let y := mix (P.outRow c.ab j) lab
      f6.2 j (σ j) + T.out f6.1 j (σ j + (σ j + P.π y)) y
  | _, _ => none

end Receiver

/-! ### The honest sender -/

/-- The sender's coins: raw labels `r`, odd difference `Δ₀`, salt `η`, offsets `D₀, D₁`,
encryption coins of every row, output salt `ζ`. -/
structure SendCoins where
  r : P.Row → P.L
  Δ₀ : {Δ : P.L // P.π Δ = 1}
  η : P.Salt
  D₀ : P.Offset
  D₁ : P.Offset
  enc : P.Row → P.EncCoins
  ζ : P.OutSalt

/-- Expectation over the sender's coins: uniform except the encryption coins, which are
independent draws from `encLaw`. -/
noncomputable def SendCoins.average (f : SendCoins P → ℝ) : ℝ :=
  𝔼 r : P.Row → P.L, 𝔼 Δ₀ : {Δ : P.L // P.π Δ = 1}, 𝔼 η : P.Salt, 𝔼 D₀ : P.Offset,
    𝔼 D₁ : P.Offset, averagePi P.encLaw fun enc => 𝔼 ζ : P.OutSalt, f ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩

namespace Sender

variable {P}

/-- The sender's key of row `i`, branch `a`. Reads `H_{i,a}` and `F_{i,a}`. -/
def key (T : P.Table) (f1 : P.Flight1) (i : P.Row) (a : ZMod 2) : P.Key :=
  P.openKey (fun a z => T.addrF i a z) (fun a t d => T.addrH i a t d) (f1 i) a

/-- The packet: both raw labels `rᵢ + a Δ₀` of every row encrypted with shared coins. Reads
`Aᵢ`, `D_U` and the four address-oracle entries of every row. -/
def packet (T : P.Table) (c : SendCoins P) (f1 : P.Flight1) : P.Packet :=
  (c.η, c.D₀, c.D₁, fun i => P.encrypt (T.setup i) T.shared (key T f1 i)
    (fun a => c.r i + a • c.Δ₀.1) (P.offset c.D₀ c.D₁) (c.enc i))

/-- The sender's state after flight 1: its packet. -/
def onFlight1 (T : P.Table) (c : SendCoins P) (m1 : Option P.Flight1) : Option P.Packet :=
  m1.map (packet T c)

/-- Flight 2: the digest (one packet-hash read). -/
def flight2 (Hb : P.BindTable) (st : Option P.Packet) : Option P.Flight2 := st.map Hb

/-- The global difference `Δ = Δ₀ + Γ`. Reads the tweak. -/
def delta (T : P.Table) (c : SendCoins P) (ρ : P.Seed) : P.L := c.Δ₀.1 + T.gamma ρ

/-- The tags `T_{j,v} = H_bit(η, ρ, j, v, λ_v(aⱼᵀ r))`. Reads the check expansion and both bit
tags of every check. -/
def tags (T : P.Table) (c : SendCoins P) (ρ : P.Seed) : P.Check → ZMod 2 → ZMod 2 :=
  fun j v => T.bit c.η ρ j v (lam P.π (delta T c ρ) v (mix (T.columns ρ j) c.r))

/-- The sender's state after flight 4: the flight and `Δ`, or `none` after an abort. -/
def onFlight3 (T : P.Table) (c : SendCoins P) (st : Option P.Packet) (m3 : Option P.Flight3) :
    Option (P.Flight4 × P.L) :=
  match st, m3 with
  | some L, some ρ => some ((L, tags T c ρ), delta T c ρ)
  | _, _ => none

/-- Flight 4. -/
def flight4 (st : Option (P.Flight4 × P.L)) : Option P.Flight4 := st.map Prod.fst

/-- Flight 6: `Y_{j,h'} = M_{j,h'} + H_out(ζ, j, h' + uⱼ, λ_{h'+uⱼ}((B r)ⱼ))`. Reads both output
hashes of every position. -/
def flight6 (T : P.Table) (c : SendCoins P) (msgs : P.Pairs) (st : Option (P.Flight4 × P.L))
    (m5 : Option P.Flight5) : Option P.Flight6 :=
  match st, m5 with
  | some s, some f5 => some (c.ζ, fun j h =>
      msgs j h + T.out c.ζ j (h + f5.2 j) (lam P.π s.2 (h + f5.2 j) (mix (P.outRow f5.1 j) c.r)))
  | _, _ => none

end Sender

end EchoOT.BatchOT
