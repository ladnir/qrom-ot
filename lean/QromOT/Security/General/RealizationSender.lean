import QromOT.Security.FiatShamir.FSDispatch

/-! # The stopped receiver check and the native corrupt-sender reduction -/
noncomputable section
namespace QromOT.BatchOT.General.Realization
open QromOT.BatchOT.FS QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender Finset
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open scoped BigOperators Classical
variable {P : Params}
/-- Event probability at the first check, averaged over the protocol's three tables.
The first-hash table and endpoint coins are conditioned on; they may depend on
the exposed tables. The native caller can make adaptive binding queries. -/
def StructuralBound (P : Params) (ε : ℕ → ℝ)
    (bad : P.Table → (Digests P → P.Seed) → P.Packet → P.Seed → Prop) (program : P.Table → P.Table := id) : Prop :=
  ∀ {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] (q : ℕ)
    (Z : P.Table → (Digests P → P.Seed) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (ρ : P.Table → (Digests P → P.Seed) → DeviceState (Wires.card W) Ref Unit)
    (first : P.Table → (Digests P → P.Seed) → P.Flight1 → BitVec P.wb)
    (keys : P.Table → (Digests P → P.Seed) → Option P.Flight1)
    (coins : P.Table → (Digests P → P.Seed) → RecvCoins P × SendCoins P),
    (∀ T F, OracleComp.IsCostBounded (portCost bindCost) (Z T F) q) →
    (𝔼 T : P.Table, 𝔼 F : Digests P → P.Seed,
      let r := (coins T F).1
      let st := initialRest (program T) ⟨first T F, F⟩ r (coins T F).2
      packetMass (cutProgram st (keys T F) (Z T F)) (zeroExtend (ρ T F) (Wires.card Empty))
        (fun L h => decide (bad T F L (F (first T F ((keys T F).getD (Receiver.flight1 (program T) r)),h))))) ≤
      ε q

/-- The first-check bound including private rank failure. -/
def RankedBound (P : Params) (ε : ℕ → ℝ)
    (k : P.Table → (Digests P → P.Seed) → P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    (p : ℝ) (program : P.Table → P.Table := id) : Prop :=
  ∀ {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] (q : ℕ)
    (Z : P.Table → (Digests P → P.Seed) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (ρ : P.Table → (Digests P → P.Seed) → DeviceState (Wires.card W) Ref Unit)
    (first : P.Table → (Digests P → P.Seed) → P.Flight1 → BitVec P.wb)
    (keys : P.Table → (Digests P → P.Seed) → Option P.Flight1)
    (coins : P.Table → (Digests P → P.Seed) → RecvCoins P × SendCoins P),
    (∀ T F, OracleComp.IsCostBounded (portCost bindCost) (Z T F) q) →
    (𝔼 T : P.Table, 𝔼 F : Digests P → P.Seed, 𝔼 G : P.BindTable,
      let r := (coins T F).1
      let st := initialRest (program T) ⟨first T F, F⟩ r (coins T F).2
      let d := first T F ((keys T F).getD (Receiver.flight1 (program T) r))
      ∑ f, (responseLaw st (keys T F) (Z T F) (zeroExtend (ρ T F) (Wires.card Empty)) G f).toReal *
        fullScore (program T) (k T F) (fun L => F (d,G L)) f) ≤
      ε q + p

theorem addRank {ε : ℕ → ℝ} (k : P.Table → (Digests P → P.Seed) → P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    {p : ℝ} (hp : 0 ≤ p) (rank : RankBound P p)
    {program : P.Table → P.Table}
    (structural : StructuralBound P ε (fun T F => structuralMark (program T) (k T F)) program) :
    RankedBound P ε k p program := by
  intro W β Ref _ _ _ q Z ρ first keys coins cost
  have hb := structural q Z ρ first keys coins cost
  apply le_trans _ (add_le_add hb (le_refl p))
  rcases isEmpty_or_nonempty P.Table with ht | ht
  · simpa [Fintype.expect_eq_sum_div_card] using hp
  conv_rhs => rhs; rw [← Fintype.expect_const (ι := P.Table) p]
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro T _
  rcases isEmpty_or_nonempty (Digests P → P.Seed) with hf | hf
  · simpa [Fintype.expect_eq_sum_div_card] using hp
  conv_rhs => rhs; rw [← Fintype.expect_const (ι := Digests P → P.Seed) p]
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro F _
  exact fullScore_le (initialRest (program T) ⟨first T F,F⟩ (coins T F).1 (coins T F).2)
    (keys T F) (Z T F) (zeroExtend (ρ T F) (Wires.card Empty)) (k T F)
    (first T F ((keys T F).getD (Receiver.flight1 (program T) (coins T F).1))) hp rank

private theorem avgGap {X : Type} [Fintype X] (f g w : X → ℝ)
    (h : ∀ x, |f x - g x| ≤ w x) : |(𝔼 x, f x) - (𝔼 x, g x)| ≤ 𝔼 x, w x := by
  rw [← expect_sub_distrib,abs_le]
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun x _ => (abs_le.mp (h x)).1
  · exact expect_le_expect fun x _ => (abs_le.mp (h x)).2

private theorem mixGap {X : Type} (μ : PMF X) (a b : X → PMF Bool) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, |(a x true).toReal - (b x true).toReal| ≤ p) :
    |(μ.bind a true).toReal - (μ.bind b true).toReal| ≤ p := by
  simpa using responseMixture μ (fun _ => ()) (fun _ => p) (fun _ => hp) a b h

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem tableGap {ε : ℕ → ℝ} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) (ρ : P.Seed) (sc : SendCoins P)
    (first : P.Flight1 → BitVec P.wb) (q : ℕ) {p : ℝ}
    (bound : RankedBound P ε (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (cost : OracleComp.IsCostBounded (portCost bindCost) Z q) (ψ : DeviceState (Wires.card W) Ref Unit) :
    let ψ' := zeroExtend ψ (Wires.card Empty)
    let r := tables fun T F G => innerReal encS keyS κ Z ψ' (fixedSim T G ⟨first,F⟩ n k) n ρ sc
    let i := tables fun T F G => idealBit cfg keyS Z ψ' (fixedSim T G ⟨first,F⟩ n k)
    |(r true).toReal - (i true).toReal| ≤ ε q + p := by
  intro ψ' r i
  let aux := nonceCoins (fun _ => 0) (fun i => k (i,0)) n ρ (Classical.arbitrary P.OutSeed)
  have h := bound q (fun _ _ => Z) (fun _ _ => ψ) (fun _ _ => first)
    (fun _ _ => some (firstFlight n)) (fun _ _ => (aux,sc)) (fun _ _ => cost)
  apply le_trans _ h
  simp only [r,i,tables,Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply]
  apply avgGap
  intro T
  apply avgGap
  intro F
  apply avgGap
  intro G
  exact fixedGap hpad encS keyS κ cfg rows solve T G ⟨first,F⟩ n k ρ sc aux Z ψ'

theorem switchedBound {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) [Nonempty P.RowPub] {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    {p : ℝ} (hp : 0 ≤ p)
    (bound : ∀ n k, RankedBound P ε (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (q : ℕ) (cost : OracleComp.IsCostBounded (portCost bindCost) Z q)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    let r := (fsSwitchedInit encS keyS).bind (realBit encS keyS κ Z (zeroExtend ψ (Wires.card Empty)))
    |(r true).toReal - (((SenderSim.flat keyS cfg).run Z ψ) true).toReal| ≤ ε q + p := by
  intro r
  have ie : (SenderSim.flat keyS cfg).run Z ψ = (SenderSim.init keyS).eval.bind
      (idealBit cfg keyS Z (zeroExtend ψ (Wires.card Empty))) := by
    rw [QMachine.run_eq_bind]
    change (((fun (s : SenderSim.Private P) => (s,({} : BatchState P))) <$> SenderSim.init keyS).eval.bind _) = _
    erw [ProbComp.eval_map,PMF.bind_map]
    rfl
  rw [ie,ideal_order encS keyS]
  dsimp only [r]
  rw [switched_order]
  unfold outer
  have positive : 0 ≤ ε q + p := add_nonneg (hε q) hp
  apply mixGap _ _ _ positive
  intro first
  apply mixGap _ _ _ positive
  intro n
  apply mixGap _ _ _ positive
  intro k
  apply mixGap _ _ _ positive
  intro ρ
  apply mixGap _ _ _ positive
  intro sc
  exact tableGap hpad encS keyS κ cfg rows solve n k ρ sc first q (bound n k) Z cost ψ

end QromOT.BatchOT.General.Realization
