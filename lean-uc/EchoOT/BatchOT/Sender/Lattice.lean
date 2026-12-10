module

public import EchoOT.BatchOT.Model.Honest

/-!
# The lattice game of the corrupt-sender proof

A challenge is one pair `(Aᵢ, Pᵢ) : RowPub × Key` per row. In the *real* law every `Aᵢ` is
uniform and `Pᵢ = P.pubKey Aᵢ (coins)` with coins drawn from `P.keyLaw`, independently per row;
in the *uniform* law `Aᵢ` and `Pᵢ` are independent and uniform. A test is any real-valued score
of the challenge, and its `advantage` is the absolute gap of its two averages. This is the
shape of `EchoOT.SenderLWE` (`advantage`, `normalChallenge`, `uniformChallenge`) for the batch
parameters, with expectations in place of `PMF`s (`RowPub` need not be inhabited). The concrete
profile relates it to the paper's `ε(T)` on 169 pairs, and `KeySwitch` reduces it further to a
single module-LWE challenge.

The reduction built from a corrupt sender is `CorruptSender.reduction` in `Sender.Games`; its
score is the game itself, and the lattice step is `|realAvg red - uniformAvg red|`.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Lattice

open scoped BigOperators

variable (P : Params)

/-- One setup value and one public key per row. -/
abbrev Challenge := P.Row → P.RowPub × P.Key

variable {P}

/-- The average of a test over the real law: uniform `Aᵢ`, honest keys. -/
noncomputable def realAvg (test : Challenge P → ℝ) : ℝ :=
  𝔼 A : P.Row → P.RowPub, averagePi P.keyLaw fun kc => test fun i => (A i, P.pubKey (A i) (kc i))

/-- The average of a test over the uniform law. -/
noncomputable def uniformAvg (test : Challenge P → ℝ) : ℝ :=
  𝔼 A : P.Row → P.RowPub, 𝔼 K : P.Row → P.Key, test fun i => (A i, K i)

/-- The decision advantage of a test. -/
noncomputable def advantage (test : Challenge P → ℝ) : ℝ := |realAvg test - uniformAvg test|

theorem advantage_nonneg (test : Challenge P → ℝ) : 0 ≤ advantage test := abs_nonneg _

end EchoOT.BatchOT.CorruptSender.Lattice
