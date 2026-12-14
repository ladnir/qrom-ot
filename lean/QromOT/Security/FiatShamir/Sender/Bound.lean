import QromOT.Security.FiatShamir.FSNativeSenderGap

/-! # The native corrupt-sender bound averaged over all four-round coins -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender Finset
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params}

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

def fsLoss (q : ℕ) (p : ℝ) : ℝ :=
  (29348 * (2^145 + 1024) / 2^416 : ℝ) * (2*(q:ℝ)+1)^2 + 1/2^336 + 1/2^292 + p

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def tables {X : Type} (body : P.Table → (Digests P → P.Seed) → P.BindTable → PMF X) : PMF X :=
  (𝒰 P.Table).bind fun T => (𝒰 (Digests P → P.Seed)).bind fun F => (𝒰 P.BindTable).bind fun G => body T F G

def innerReal {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) (S : SenderSim.Private P) (n : FirstNonce P)
    (ρ : P.Seed) (sc : SendCoins P) : PMF Bool :=
  (𝒰 P.OutSeed).bind fun ab => (𝒰 (P.Row → ZMod 2)).bind fun b => realBit encS keyS κ Z ψ (fixedReal S n ρ sc ab b)

theorem tableGap {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) (ρ : P.Seed) (sc : SendCoins P)
    (first : P.Flight1 → BitVec P.wb) (q : ℕ) {p : ℝ}
    (bound : FirstCheckWithRank P (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (cost : OracleComp.IsCostBounded (portCost bindCost) Z q) (ψ : DeviceState (Wires.card W) Ref Unit) :
    let ψ' := zeroExtend ψ (Wires.card Empty)
    let r := tables fun T F G => innerReal encS keyS κ Z ψ' (fixedSim T G ⟨first,F⟩ n k) n ρ sc
    let i := tables fun T F G => idealBit cfg keyS Z ψ' (fixedSim T G ⟨first,F⟩ n k)
    |(r true).toReal - (i true).toReal| ≤ fsLoss q p := by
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

def outer {X : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (body : (P.Flight1 → BitVec P.wb) → FirstNonce P → (P.Row × ZMod 2 → P.KeyCoins) →
      P.Seed → SendCoins P → PMF X) : PMF X :=
  (𝒰 (P.Flight1 → BitVec P.wb)).bind fun first => (𝒰 (FirstNonce P)).bind fun n =>
    (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k => (𝒰 P.Seed).bind fun ρ =>
      (sendCoinsS P encS).eval.bind fun sc => body first n k ρ sc

theorem switched_order [Nonempty P.RowPub] {X : Type} (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (observeState : State P → PMF X) :
    (fsSwitchedInit encS keyS).bind observeState =
    outer encS keyS fun first n k ρ sc => tables fun T F G =>
      (𝒰 P.OutSeed).bind fun ab => (𝒰 (P.Row → ZMod 2)).bind fun b =>
        observeState (fixedReal (fixedSim T G ⟨first,F⟩ n k) n ρ sc ab b) := by
  simp only [fsSwitchedInit,fsInitWith,switchedRun,PMF.bind_bind,PMF.bind_map,Function.comp_def,outer,tables]
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext G; arg 2; ext F; arg 2; ext b; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext G; arg 2; ext F; arg 2; ext b; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext G; arg 2; ext F; arg 2; ext b; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext G; arg 2; ext F; arg 2; ext b; arg 2; ext T; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext G; arg 2; ext F; arg 2; ext b; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext sc; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext sc; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext sc; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext sc; arg 2; ext T; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext ρ; arg 2; ext sc; arg 2; ext T; arg 2; ext F; arg 2; ext G; rw [PMF.bind_comm]
  rfl

omit [Nonempty P.OutSeed] in
theorem ideal_order {X : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (observeState : SenderSim.Private P → PMF X) :
    (SenderSim.init keyS).eval.bind observeState =
      outer encS keyS fun first n k _ _ => tables fun T F G =>
        observeState (fixedSim T G ⟨first,F⟩ n k) := by
  simp only [outer,tables,PMF.bind_const,SenderSim.init,ProbComp.eval_bind,ProbComp.eval_uniform,
    ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext first; arg 2; ext n; arg 2; ext k; arg 2; ext T; rw [PMF.bind_comm]
  rfl

/-- The switched-key native experiment versus the actual joint ideal
simulator, for any caller whose coherent binding queries fit its budget. -/
theorem switchedBound [Nonempty P.RowPub] {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    {p : ℝ} (hp : 0 ≤ p)
    (bound : ∀ n k, FirstCheckWithRank P (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (q : ℕ) (cost : OracleComp.IsCostBounded (portCost bindCost) Z q)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    let r := (fsSwitchedInit encS keyS).bind (realBit encS keyS κ Z (zeroExtend ψ (Wires.card Empty)))
    |(r true).toReal - (((SenderSim.flat keyS cfg).run Z ψ) true).toReal| ≤ fsLoss q p := by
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
  have positive : 0 ≤ fsLoss q p := by unfold fsLoss; positivity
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

end QromOT.BatchOT.FS
