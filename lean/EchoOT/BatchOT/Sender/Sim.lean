module

public import EchoOT.BatchOT.Model.Honest

/-!
# The corrupt-sender simulator

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Sim.lean` (see `VENDORED.md`): the solver
interface and the pure core (lines 1–167). The imports `EchoOT.BatchOT.Model` and
`CslibFrontier.Probability.Product` are replaced by `EchoOT.BatchOT.Model.Honest`; the `Prog`
helpers, the four `Prog` programs, `senderSim` and the operation budget are dropped. The rest, this
docstring included, is unchanged; the docstring still describes the dropped `Prog` programs.

`senderSim cfg : SenderSimulator P` replaces the honest receiver. It is explicit `Prog` code:

* **flight 1** (`simFlight1`): draw the flight-1 nonce `n : FirstNonce P` (per row `tᵢ`, the pads
  `d_{i,·}` and `z_{i,·}`), a raw choice `b`, and key coins `k (i, a)` for *both* branches of every
  row; read `Aᵢ`, generate both keys `P.pubKey Aᵢ (k (i, a))` (charged as ring multiplications),
  and program the four address cells per row exactly as `programFirst` does, so that the
  sender's opening (`Sender.key`) gives both keys (`key_programFirst`). Flight 1 is
  `firstFlight n`. Both secrets are kept.
* **flight 3** (`simFlight3`): draw `ρ`; send it if a digest arrived, and remember the digest.
* **flight 5** (`simFlight5`): on an opened packet, read the packet hash at it (the digest check),
  read `D_U`, the check and tweak expansions at `ρ`, and the bit tags at every point the checks
  and the class search look at (`readBits`, a local copy of the tag oracle). Decrypt both
  branches of every row with the two secrets (charged), run the public format check and the
  honest tag checks with the simulator's own `b`. On success find the difference class of the
  passing set (`findClass`, one charged solve per row), draw the output-map seed and a *uniform*
  correction `u`, and send them.
* **finish** (`simFinish`): on flight 6, read both output hashes of every position and `send`
  both effective messages of every position (`simPairs`) to the functionality; otherwise `abort`.

The decision logic is pure code on a `View` of the oracle (`branchLabel`, `passes`,
`findClass`, `outLabel`, `simPairs`); the games of `Sender.Games` evaluate the same functions on
the table itself (`Params.Table.viewAt`).

The class search needs an `𝔽₂` solver; it is a parameter (`ClassSolver`, with the contract
`ClassSolver.Correct`), as are explicit enumerations of the rows and checks (`SimConfig`,
contract `SimConfig.Complete`). Nothing is defined by `Classical`, by existence or by a search
over choice vectors: the class search tries the `|Row|` candidate differences `Dᵢ`.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender

open Finset
open scoped BigOperators

variable {P : Params}

/-! ### The solver interface -/

variable (P) in
/-- A homogeneous binary solver with a support mask: given columns `a j`, the allowed rows
`mask` and the active equations `eqs`, it returns a nonzero `w` supported on `mask` with
`⟨a j, w⟩ = 0` for every active `j`, if one exists. -/
abbrev ClassSolver := (P.Check → P.Row → ZMod 2) → (P.Row → Bool) → (P.Check → Bool) →
  Option (P.Row → ZMod 2)

/-- The contract of a class solver (soundness and completeness, as `GaussF2.findNonzeroOn`). -/
def ClassSolver.Correct (solve : ClassSolver P) : Prop :=
  ∀ a mask eqs,
    (∀ w, solve a mask eqs = some w →
      w ≠ 0 ∧ (∀ i, mask i = false → w i = 0) ∧ ∀ j, eqs j = true → dot (a j) w = 0) ∧
    (solve a mask eqs = none → ∀ w : P.Row → ZMod 2, (∀ i, mask i = false → w i = 0) →
      (∀ j, eqs j = true → dot (a j) w = 0) → w = 0)

variable (P) in
/-- Explicit data the simulator runs on: enumerations of the rows and checks, the solver, and
the number of ring multiplications of one key generation (`Aᵢ sᵢ` with `Aᵢ ∈ 𝓡^{3×2}`: 6). -/
structure SimConfig where
  rows : List P.Row
  checks : List P.Check
  solve : ClassSolver P
  keyMuls : ℕ

/-- The enumerations are complete. -/
def SimConfig.Complete (cfg : SimConfig P) : Prop :=
  (∀ i, i ∈ cfg.rows) ∧ ∀ j, j ∈ cfg.checks

/-! ### The pure core -/

variable (P) in
/-- What the decision logic reads from the main table after flight 4: `D_U`, the check and
tweak expansions at `ρ`, and the bit tags at the opened salt and `ρ`. -/
structure View where
  shared : P.SharedPub
  checkVal : P.CheckVal
  tweakVal : P.TweakVal
  bit : P.Check → ZMod 2 → P.L → ZMod 2

/-- The view of table `T` at salt `η` and seed `ρ`. -/
def _root_.EchoOT.BatchOT.Params.Table.viewAt (T : P.Table) (η : P.Salt) (ρ : P.Seed) : View P :=
  ⟨T.shared, T.checkExp ρ, T.tweakExp ρ, T.bit η ρ⟩

/-- The effective label of branch `a` of row `i`: the decryption with the secret of that
branch, plus `a • Γ`. -/
def branchLabel (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet) (i : P.Row)
    (a : ZMod 2) : P.L :=
  P.dec V.shared (P.secret (k i a)) (L.2.2.2 i) a (P.offset L.2.1 L.2.2.1 a) +
    a • P.tweak V.tweakVal

/-- The zero-branch effective labels `c0`. -/
def zeroLabel (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet) : P.Row → P.L :=
  fun i => branchLabel V k L i 0

/-- The effective differences `Dᵢ = c1ᵢ - c0ᵢ` (the tweak included). -/
def diff (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet) : P.Row → P.L :=
  fun i => branchLabel V k L i 1 - branchLabel V k L i 0

/-- The labels of raw choice `b`. -/
def labelsAt (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet)
    (b : P.Row → ZMod 2) : P.Row → P.L :=
  fun i => branchLabel V k L i (b i)

/-- The combined label of check `j` for raw choice `b`. -/
def checkLab (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (L : P.Packet)
    (b : P.Row → ZMod 2) (j : P.Check) : P.L :=
  mix (P.column V.checkVal j) (labelsAt V k L b)

/-- The public format check of every row ciphertext. -/
def formatsOk (L : P.Packet) : Bool := decide (∀ i, P.formatValid (L.2.2.2 i) = true)

/-- The honest tag checks for raw choice `b`. -/
def passes (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (b : P.Row → ZMod 2) : Bool :=
  decide (∀ j, f4.2 j (P.π (checkLab V k f4.1 b j)) =
    V.bit j (P.π (checkLab V k f4.1 b j)) (checkLab V k f4.1 b j))

/-- The tag condition of check `j` for a shift in the class of difference `D` (the condition
of `PassingSet.classSubmodule`). -/
def tagCond (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (b : P.Row → ZMod 2) (D : P.L) (j : P.Check) : Bool :=
  decide (f4.2 j (P.π (checkLab V k f4.1 b j) + 1) =
    V.bit j (P.π (checkLab V k f4.1 b j) + 1) (checkLab V k f4.1 b j + D))

/-- The class search: the first row `i` (in `cfg.rows`) whose difference `Dᵢ` is odd and whose
class carries a nonzero passing shift, i.e. a nonzero `w` on the rows with difference `Dᵢ`
that is orthogonal to every check whose tag condition fails. -/
def findClass (cfg : SimConfig P) (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f4 : P.Flight4) (b : P.Row → ZMod 2) : Option P.L :=
  cfg.rows.findSome? fun i =>
    let D := diff V k f4.1 i
    if P.π D = 1 ∧ (cfg.solve (P.column V.checkVal) (fun i' => decide (diff V k f4.1 i' = D))
        (fun j => !tagCond V k f4 b D j)).isSome = true then some D else none

/-- The output labels `ystar j = (B c(b))_j` of the simulator's own passing choice. -/
def outLabel (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (b : P.Row → ZMod 2) (ab : P.OutSeed) (j : Fin P.n) : P.L :=
  mix (P.outRow ab j) (labelsAt V k f4.1 b)

/-- Both effective messages of every position, from the final packet `Y`, the output hash
`Hout` at the received output salt, the class difference `D`, the output labels `ystar` and the
correction `u`: `Y j s + Hout j (s + u j) (λ_{s + u j}(ystar j))`. -/
def simPairs (Hout : Fin P.n → ZMod 2 → P.L → P.M) (D : P.L) (ystar : Fin P.n → P.L)
    (u : Fin P.n → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M) : P.Pairs :=
  fun j s => Y j s + Hout j (s + u j) (lam P.π D (s + u j) (ystar j))

/-- The tag-oracle points read in flight 5: the honest check slot of every check, and the other
slot shifted by `Dᵢ` for every row and check (class search). -/
def bitPoints (cfg : SimConfig P) (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f4 : P.Flight4) (b : P.Row → ZMod 2) : List (P.Check × ZMod 2 × P.L) :=
  cfg.checks.map (fun j => (j, P.π (checkLab V k f4.1 b j), checkLab V k f4.1 b j)) ++
    cfg.rows.flatMap fun i => cfg.checks.map fun j =>
      (j, P.π (checkLab V k f4.1 b j) + 1, checkLab V k f4.1 b j + diff V k f4.1 i)

/-- The output-hash points read at the end: both slots of every position. -/
def outPoints (D : P.L) (ystar : Fin P.n → P.L) (u : Fin P.n → ZMod 2) :
    List (Fin P.n × ZMod 2 × P.L) :=
  (List.finRange P.n).flatMap fun j => ([0, 1] : List (ZMod 2)).map fun s =>
    (j, s + u j, lam P.π D (s + u j) (ystar j))

end EchoOT.BatchOT.CorruptSender
