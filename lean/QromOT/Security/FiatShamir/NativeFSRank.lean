module

public import QromOT.Security.FiatShamir.NativeFSCut
import all CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle
import QromOT.Security.FiatShamir.NativeFSHelpers

/-! # The private rank test after adaptive selection of a full response
The switched-key experiment samples the raw choices and the output-map seed
after the caller fixes both the ciphertext packet and its tags.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum Finset
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open CorruptSender CorruptSender.Proofs
open scoped BigOperators Classical
variable {P : Params}

/-- Full response, including tags, retained by the stopped check. -/
def fullResponse : CutRest P → Option P.Flight4
  | .inl _ => none
  | .inr f => some f

def responseLaw {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (st : State P) (K : Option P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (s : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) (G : P.BindTable) : PMF (Option P.Flight4) :=
  ((ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
    (((cutMachine st K).host W).runFrom Z (G,.inl st)) s).map Prod.fst).map (fun x => fullResponse x.2.2)

private theorem law_packet {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (st : State P) (K : Option P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (s : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) (G : P.BindTable) :
    ((responseLaw st K Z s G).map (Option.map Prod.fst)) =
    (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) (cutProgram st K Z G) s).map Prod.fst := by
  simp only [responseLaw, cutProgram, ProbOracleComp.runWith_map, PMF.map_comp]
  apply congrArg (fun f => PMF.map f _)
  funext x
  rcases x with ⟨⟨y,G,r⟩,a⟩
  cases r <;> rfl

def structuralMark (T : P.Table) (k : P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    (L : P.Packet) (r : P.Seed) : Prop :=
  ZeroEv (T.viewAt L.1 r) (k L) L ∨ SepEv (T.viewAt L.1 r) (k L) L

/-- Score of one fixed full response. Private coins are independent uniform in this
experiment. Both the structural mark and the rank test keep the same challenge. -/
def fullScore (T : P.Table) (k : P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    (challenge : P.Packet → P.Seed) : Option P.Flight4 → ℝ
  | none => 0
  | some f =>
    let r := challenge f.1
    if structuralMark T k f.1 r then 1 else
      𝔼 y : (P.Row → ZMod 2) × P.OutSeed,
        if RankAt T r (k f.1) y.1 y.2 (some f) then (1:ℝ) else 0

/-- Adding the private test to the very same native run costs at most the rank
bound, even if the caller chooses all the tags or withholds its response. -/
theorem fullScore_le {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (st : State P) (K : Option P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (s : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit)
    (k : P.Packet → P.Row → ZMod 2 → P.KeyCoins) (d : BitVec P.wb)
    {p : ℝ} (hp : 0 ≤ p) (rank : RankBound P p) :
    (𝔼 G : P.BindTable, ∑ f, (responseLaw st K Z s G f).toReal *
      fullScore st.T k (fun L => st.H.challenge (d,G L)) f) ≤
      packetMass (cutProgram st K Z) s (fun L h => decide (structuralMark st.T k L
        (st.H.challenge (d,h)))) + p := by
  let g (G : P.BindTable) (o : Option P.Packet) : ℝ :=
    (o.map (fun L => if structuralMark st.T k L (st.H.challenge (d,G L)) then (1:ℝ) else 0)).getD 0
  unfold packetMass
  rw [← Fintype.expect_const (ι := P.BindTable) p, ← Finset.expect_add_distrib]
  apply expect_le_expect
  intro G _
  let ν := responseLaw st K Z s G
  simp only [decide_eq_true_eq]
  change (∑ f, (ν f).toReal * _) ≤ (∑ b, g G b * _) + p
  simp_rw [← law_packet, mul_comm (g G _)]
  rw [sum_toReal_map_mul]
  change _ ≤ (∑ f, (ν f).toReal * g G (Option.map Prod.fst f)) + p
  conv_rhs => rhs; rw [← one_mul p, ← sum_toReal_pmf ν, Finset.sum_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro f _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  cases f with
  | none => simpa [fullScore,g] using hp
  | some f =>
    by_cases h : structuralMark st.T k f.1 (st.H.challenge (d,G f.1))
    · simpa [fullScore,g,h] using hp
    · simpa [fullScore,g,h] using rankAt_prob hp rank st.T (st.H.challenge (d,G f.1)) (k f.1) (some f)


/-- The first-check bound including private rank failure. -/
def FirstCheckWithRank (P : Params)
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
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * (2*(q:ℝ)+1)^2 + 1/2^336 + 1/2^292 + p

theorem addPrivateRank (k : P.Table → (Digests P → P.Seed) → P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    {p : ℝ} (hp : 0 ≤ p) (rank : RankBound P p)
    {program : P.Table → P.Table}
    (structural : FirstCheckBound P (fun T F => structuralMark (program T) (k T F)) program) :
    FirstCheckWithRank P k p program := by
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

/-- Native first-check bound with delayed private coins under the reference profile. -/
theorem referenceFirstCheckWithRank (k : PacketKeys reference) :
    FirstCheckWithRank reference (fun T F => k T (Function.curry F)) (1/2^41) :=
  addPrivateRank (program := id) _ (by positivity) referenceRank (referenceFirstCheck k)

/-- Native first-check bound with delayed private coins under the compact profile. -/
theorem compactFirstCheckWithRank (k : PacketKeys compact) :
    FirstCheckWithRank compact (fun T F => k T (Function.curry F)) (1/2^41) :=
  addPrivateRank (program := id) _ (by positivity) compactRank (compactFirstCheck k)

end QromOT.BatchOT.FS
