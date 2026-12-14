import QromOT.Security.Sender.Case.Lift
import QromOT.Security.Sender.Prog.Step1
import QromOT.Security.Sender.Prog.Step11
import QromOT.Security.Sender.Refresh.Step
import QromOT.Security.Sender.Key.Step
import QromOT.Security.Sender.SimS.Ideal
import QromOT.Security.Reduction.Budget

/-!
# The corrupt-sender chain

The chain of the corrupt-sender case, every step on the environment composite of `SenderCase`:

```
real =0,1 h1 ≈2 h2 ≈3 h3 ≈4 blind h3 =4b full h3 ≈5 full h5 =6a full h5L ≈6 full h6 =7 full h7
  ≈8 full h8 =8b blind h8 ≈9 h8 =9→10 h9E ≈10 h10 ≈11 h11 =12 ideal(simS)
```

(`hX` alone is hybrid `X` over `hashTable P`.) Steps 4b, 8b (exact) and 5, 8 (`ε₂ (Qb + 1) 1`)
are taken as hypotheses in fixed forms, `EnvEq` and `EnvMarkLe`, until their proofs land
(worker S2 (a), `Sender/Mark/`, and stream 1). Every other step is proved: steps 0+1, 2, 3, 10,
11, 12 by S1, and steps 4, 6a, 6, 7, 9, 9→10 in `Sender/Case/Lift.lean`.

## Main definitions

* `senderBound P pz ps pr Qm Qb`: `4 Qm/√|Seed| + 2 Qm √firstCover/√|FirstNonce| + 2 ε₁ (Qb+1)
  + 2 ε₂ (Qb+1) 1 + pz + ps + pr`.
* `EnvEq`, `EnvMarkLe`: the forms of the hypotheses (H4b)/(H8b) and (H5)/(H8).

## Main results

* `senderCase_of_steps`: `SenderCase` for `simS` and `R0`, given (H4b), (H8b), (H5), (H8).
* `senderCase_qAdvantage_le_of_steps`: the same as a bound on `qAdvantage` at the polynomial
  budgets.
-/

namespace QromOT.BatchOTq.Sender.Case

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction
  QromOT.BatchOTq.Sender.Back QromOT.BatchOTq.Sender.Bridge

open scoped NNReal

variable {P : Params}

/-! ### The bound and the forms of the open steps -/

variable (P) in
/-- **The corrupt-sender bound**: twice the refresh (`2 Qm/√|Seed|` each way), the boundary move,
twice E1 and twice E2 at `q = Qb + 1`, `r = 1`, and the three flag bounds. -/
noncomputable def senderBound (pz ps pr : ℝ) (Qm Qb : ℕ) : ℝ :=
  4 * Qm / √(Fintype.card P.Seed) +
    2 * Qm * √(QromOT.BatchOT.firstCover P : ℝ) / √(Fintype.card (FirstNonce P)) +
    2 * (extractErr₁ P.wb (Qb + 1) : ℝ) + 2 * (extractErr₂ P.wb (Qb + 1) 1 : ℝ) + pz + ps + pr

variable (P) in
/-- **An exact step on the environment composite**: for every adversary, environment program and
state, the composites of the lifted adversary with `N₁` and with `N₂` run alike. The form of
(H4b) and (H8b). -/
def EnvEq {O : Type} [Wires O]
    (N₁ N₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P)) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit),
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp N₁).run
        Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp N₂).run
        Z ρ

variable (P) in
/-- **An E2 step on the environment composite**: for every adversary, environment program, state
and event, if the program linked against the lifted adversary makes packet-hash queries of cost at
most `Qb` (`bindCost`), the composites with `N₁` and `N₂` give the event probabilities within
`ε₂ = extractErr₂ P.wb (Qb + 1) 1`. The form of (H5) and (H8). -/
def EnvMarkLe {O : Type} [Wires O]
    (N₁ N₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P)) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (Qb : ℕ),
    OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb →
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          N₁).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          N₂).run Z ρ).toOuterMeasure S).toReal| ≤ extractErr₂ P.wb (Qb + 1) 1

/-- The bound is the sum of the steps' bounds. -/
theorem senderBound_eq (pz ps pr : ℝ) (Qm Qb : ℕ) :
    senderBound P pz ps pr Qm Qb =
      2 * Qm / √(Fintype.card P.Seed) + 2 * Qm / √(Fintype.card P.Seed) +
        2 * Qm * √(QromOT.BatchOT.firstCover P : ℝ) / √(Fintype.card (FirstNonce P)) +
        (extractErr₁ P.wb (Qb + 1) : ℝ) + (extractErr₁ P.wb (Qb + 1) : ℝ) +
        (extractErr₂ P.wb (Qb + 1) 1 : ℝ) + (extractErr₂ P.wb (Qb + 1) 1 : ℝ) +
        (pz + ps + pr) := by
  unfold senderBound
  ring

/-! ### The chain -/

section Chain

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty P.RowPub]

/-- **The corrupt-sender case from its steps**: `SenderCase` holds for the simulator `simS` and
the reduction `R0` with the bound `senderBound P pz ps pr`, given the pad law `hpad`, the class
solver's hypotheses `hrows`, `hsolve`, the three flag bounds, and the four open steps in their
fixed forms: (H4b) `full h3 = blind h3`, (H8b) `full h8 = blind h8`, (H5)
`|full h3 − full h5| ≤ ε₂`, (H8) `|full h7 − full h8| ≤ ε₂`. -/
theorem senderCase_of_steps (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (hpad : ∀ x : P.Pad, x + x = 0) (hrows : ∀ i, i ∈ scfg.rows)
    (hsolve : scfg.solve.Correct) {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps)
    (hr : RankBound P pr)
    (h4b : EnvEq P (full P keyS scfg HybCfg.h3) (blind P keyS scfg HybCfg.h3))
    (h8b : EnvEq P (full P keyS scfg HybCfg.h8) (blind P keyS scfg HybCfg.h8))
    (h5 : EnvMarkLe P (full P keyS scfg HybCfg.h3) (full P keyS scfg HybCfg.h5))
    (h8 : EnvMarkLe P (full P keyS scfg HybCfg.h7) (full P keyS scfg HybCfg.h8)) :
    SenderCase P encS keyS (fun _ => SimS.simS P keyS scfg) (fun _ => Key.R0 P keyS scfg)
      (senderBound P pz ps pr) := by
  intro AdvQ AdvR LAdv A κ WZ _ Ref _ _ α Z ρ S Qm Qb hQm hQb
  have hpr : 0 ≤ pr := by
    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty {Δ : P.L // P.π Δ = 1})
    exact rankBound_nonneg hr ⟨x, hx⟩
  -- the exact steps
  rw [Prog.step1S_exec P keyS scfg encS κ hpad A Z ρ, SimS.step12S P keyS scfg A κ Z ρ]
  have e4b := h4b AdvQ AdvR LAdv A κ WZ Ref α Z ρ
  have e6a := step6aS_exec keyS scfg (hashOf (extractableHash P)) A κ Z ρ
  have e7 := step7S_exec keyS scfg (hashOf (extractableHash P)) A κ hrows hsolve Z ρ
  have e8b := h8b AdvQ AdvR LAdv A κ WZ Ref α Z ρ
  have e910 := step9to10S_exec keyS scfg A κ Z ρ
  -- the steps with an error
  have d2 := Refresh.step2S_exec keyS scfg A κ Z ρ S hQm
  have d3 := Key.step3S keyS scfg A κ Z ρ S
  have d4 := step4S_exec keyS scfg A κ Z ρ S hQb
  have d5 := h5 AdvQ AdvR LAdv A κ WZ Ref α Z ρ S Qb hQb
  have d6 := step6S_exec keyS scfg (hashOf (extractableHash P)) A κ hz hs hpr hr Z ρ S
  have d8 := h8 AdvQ AdvR LAdv A κ WZ Ref α Z ρ S Qb hQb
  have d9 := step9S_exec keyS scfg A κ Z ρ S hQb
  have d10 := Refresh.step10S_exec keyS scfg A κ Z ρ S hQm
  have d11 := Prog.step11S_exec keyS scfg A κ Z hQm ρ S
  -- glue the exact steps into the neighbouring bounds
  rw [← e4b] at d4
  rw [e6a] at d5
  rw [e7] at d6
  rw [e8b] at d8
  rw [e910] at d9
  rw [senderBound_eq]
  obtain ⟨d2l, d2r⟩ := abs_le.mp d2
  obtain ⟨d3l, d3r⟩ := abs_le.mp (le_of_eq d3)
  obtain ⟨d4l, d4r⟩ := abs_le.mp d4
  obtain ⟨d5l, d5r⟩ := abs_le.mp d5
  obtain ⟨d6l, d6r⟩ := abs_le.mp d6
  obtain ⟨d8l, d8r⟩ := abs_le.mp d8
  obtain ⟨d9l, d9r⟩ := abs_le.mp d9
  obtain ⟨d10l, d10r⟩ := abs_le.mp d10
  obtain ⟨d11l, d11r⟩ := abs_le.mp d11
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Chain

/-! ### At the polynomial budgets -/

section Budgets

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty P.RowPub]
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
  {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
  {pZ : Polynomial ℕ}

/-- **The corrupt-sender case as an advantage bound, from its steps**: for an adversary with call
budget `pA` and an environment with call budget `pZ`, the environment's advantage in telling the
real execution from the ideal one with `simS`, with the sender corrupted, is at most
`senderBound P pz ps pr Q Q` plus the gap of the reduction `R0` against the key game at the event
`{true}`, where `Q = (countPoly pA pZ).eval κ`. -/
theorem senderCase_qAdvantage_le_of_steps (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (hpad : ∀ x : P.Pad, x + x = 0)
    (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct) {pz ps pr : ℝ}
    (hz : ZeroBound P pz) (hs : SepBound P ps) (hr : RankBound P pr)
    (h4b : EnvEq P (full P keyS scfg HybCfg.h3) (blind P keyS scfg HybCfg.h3))
    (h8b : EnvEq P (full P keyS scfg HybCfg.h8) (blind P keyS scfg HybCfg.h8))
    (h5 : EnvMarkLe P (full P keyS scfg HybCfg.h3) (full P keyS scfg HybCfg.h5))
    (h8 : EnvMarkLe P (full P keyS scfg HybCfg.h7) (full P keyS scfg HybCfg.h8))
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A (fun _ => SimS.simS P keyS scfg)) {0} Z κ z : ℝ) ≤
      senderBound P pz ps pr ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0 P keyS scfg).comp ((KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0 P keyS scfg).comp ((KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| :=
  Final.senderCase_qAdvantage_le
    (senderCase_of_steps encS keyS scfg hpad hrows hsolve hz hs hr h4b h8b h5 h8) hA hZ κ z

end Budgets

end QromOT.BatchOTq.Sender.Case
