module

public import EchoOT.BatchOTq.Receiver.Statement
public import EchoOT.BatchOTq.Receiver.Rows.Hiding
public import EchoOT.BatchOT.Sender.Lattice
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Reduction

/-!
# The statement of the corrupt-sender case

`SenderCase P encS keyS simS R0 ε`: with the sender corrupted (`C = {0}`), the real execution of
`batchOT P encS keyS` and the ideal execution of `fbatchOT P` with the adversary in front of the
simulator `simS` differ, on every event, by at most `ε Qm Qb` plus the advantage of the reduction
`R0`, with the adversary lifted in front of it, against the 169-key game `KeyGame P keyS`. `Qm`
and `Qb` bound the coherent main-table and packet-hash queries of
`((A κ {0}).liftRight …).host WZ).link Z`, as in `ReceiverCase`.

## The key game

`KeyGame P keyS` is the game of `Sender/Lattice.lean` (`Lattice.realAvg`, `Lattice.uniformAvg`)
as a `QGame` with one classical port `challenge`, constant in `κ`. Both worlds draw the challenge
`(Aᵢ, Pᵢ)ᵢ` at `init`; `challenge` returns it, lends nothing and changes nothing.

* left (real): `Aᵢ` uniform, `Pᵢ = pubKey Aᵢ (coins)`, the coins drawn by `keyS` for every row;
* right: `Aᵢ` and `Pᵢ` uniform.

`keyGame_left_expect` and `keyGame_right_expect` check them against `realAvg` and `uniformAvg`.

## Main definitions

* `KeyQ`, `KeySpec`, `keyReal`, `keyUniform`, `keyWorld`, `KeyGame`.
* `SenderRed P RReg`: the machines of a sender reduction: register `RReg`, importing exactly
  `KeyGame`'s interface, exporting `π`'s routed interface (`RLend P`, `RSpec P`), as
  `QReduction.machine` requires.
* `SenderCase`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.CorruptSender Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped BigOperators

variable (P : Params)

/-! ### The key game -/

/-- The port of the key game. -/
inductive KeyQ : Type
  /-- The whole challenge. -/
  | challenge

/-- The reply of the key game's port: one setup value and one public key per row. -/
abbrev KeySpec : KeyQ → Type := fun _ => Lattice.Challenge P

variable [Nonempty P.RowPub]

/-- The real challenge: uniform setup values, honest public keys with coins drawn by `keyS`. -/
noncomputable def keyReal (keyS : ProbComp P.KeyCoins) : ProbComp (Lattice.Challenge P) := do
  let A ← ProbComp.uniform (P.Row → P.RowPub)
  let kc ← samplePi keyS
  return fun i => (A i, P.pubKey (A i) (kc i))

/-- The uniform challenge. -/
noncomputable def keyUniform : ProbComp (Lattice.Challenge P) := do
  let A ← ProbComp.uniform (P.Row → P.RowPub)
  let K ← ProbComp.uniform (P.Row → P.Key)
  return fun i => (A i, K i)

/-- A world of the key game: the challenge, drawn at `init` by `law`, returned by `challenge`. -/
noncomputable def keyWorld (law : ProbComp (Lattice.Challenge P)) :
    QWorld (fun _ _ => Empty) (KeySpec P) where
  O _ := Empty
  machine _ :=
    { State := Lattice.Challenge P
      init := law
      handle := fun _ ch => pure (ch, ch) }

/-- **The 169-key game**: left real, right uniform. -/
noncomputable def KeyGame (keyS : ProbComp P.KeyCoins) : QGame where
  ι := KeyQ
  spec := KeySpec P
  L := fun _ _ => Empty
  left := keyWorld P (keyReal P keyS)
  right := keyWorld P (keyUniform P)

/-! ### Checks against the old averages -/

section Checks

omit [Nonempty P.RowPub]

variable {P}

private theorem sum_toReal_bind {α β : Type} [Fintype α] [Fintype β] (μ : PMF α) (k : α → PMF β)
    (f : β → ℝ) :
    ∑ b, ((μ.bind k) b).toReal * f b = ∑ a, (μ a).toReal * ∑ b, ((k a) b).toReal * f b := by
  simp only [PMF.bind_apply, tsum_fintype]
  simp only [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top μ a)
    (PMF.apply_ne_top (k a) _), ENNReal.toReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem sum_toReal_pure {β : Type} [Fintype β] [DecidableEq β] (b₀ : β) (f : β → ℝ) :
    ∑ b, ((PMF.pure b₀) b).toReal * f b = f b₀ := by
  simp only [PMF.pure_apply]
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

private theorem sum_toReal_uniform {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∑ a, ((Probability.PMF.uniformOfFintype α) a).toReal * g a = 𝔼 a, g a := by
  simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  rw [inv_mul_eq_div]

variable [Nonempty P.RowPub]

/-- **The real challenge is `realAvg`'s law**: with `keyS.eval = P.keyLaw`, the average of a test
over the left world's challenge is `Lattice.realAvg`. -/
theorem keyReal_expect (keyS : ProbComp P.KeyCoins) (hk : keyS.eval = P.keyLaw)
    (test : Lattice.Challenge P → ℝ) :
    ∑ ch, ((keyReal P keyS).eval ch).toReal * test ch = Lattice.realAvg test := by
  classical
  simp only [keyReal, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    sum_toReal_bind, sum_toReal_pure, sum_toReal_uniform]
  unfold Lattice.realAvg averagePi
  refine Finset.expect_congr rfl fun A _ => Finset.sum_congr rfl fun kc _ => ?_
  rw [Receiver.Rows.samplePi_eval, hk, ENNReal.toReal_prod]

/-- **The uniform challenge is `uniformAvg`'s law.** -/
theorem keyUniform_expect (test : Lattice.Challenge P → ℝ) :
    ∑ ch, ((keyUniform P).eval ch).toReal * test ch = Lattice.uniformAvg test := by
  classical
  simp only [keyUniform, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    sum_toReal_bind, sum_toReal_pure, sum_toReal_uniform]
  rfl

end Checks

/-! ### Sender reductions and the statement -/

/-- The machines of a sender reduction: register `RReg`, importing exactly the key game's
interface, exporting the routed interface of `batchOT`. -/
abbrev SenderRed (RReg : Type) : Type 1 :=
  QMachine RReg (fun _ : KeyQ => Empty) (KeySpec P) (RLend P) (RSpec P)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The corrupt-sender case**: with the sender corrupted, the real execution of `batchOT` and the
ideal execution of `fbatchOT` with the adversary in front of `simS` differ, on every event, by at
most `ε Qm Qb` plus the gap of the adversary, lifted past the party port, in front of the reduction
`R0` composed with the two worlds of `KeyGame P keyS`. `Qm` and `Qb` bound the coherent main-table
and packet-hash queries of the environment's program linked against the lifted adversary. -/
def SenderCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (simS : (κ : ℕ) → Simulator P (SReg κ)) {RReg : ℕ → Type}
    [∀ κ, Wires (RReg κ)] (R0 : (κ : ℕ) → SenderRed P (RReg κ)) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (Qm Qb : ℕ),
    OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm →
    OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb →
    |(((qExecMachine (batchOT P encS keyS) A κ {0}).run Z ρ).toOuterMeasure S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simS) κ {0}).run Z ρ).toOuterMeasure S).toReal| ≤
      ε Qm Qb +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((KeyGame P keyS).left κ))).run Z ρ).toOuterMeasure S).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((KeyGame P keyS).right κ))).run Z ρ).toOuterMeasure S).toReal|

end EchoOT.BatchOTq.Sender
