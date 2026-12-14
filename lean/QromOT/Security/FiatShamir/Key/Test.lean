import QromOT.Security.FiatShamir.Key.Inline

/-! # The native MLWE distinguisher for the four-round sender case -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev Workspace (P : Params) := Empty ⊕
  (ROWires P.Addr P.w ⊕ ROWires P.Packet P.wb) ⊕
  (ROWires P.Flight1 P.wb ⊕ ROWires (Digests P) (bits P.Seed))

abbrev kernel (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    Compact.Parallel.Closed (Workspace P) (CutLend P) (CutReply P) :=
  (sampleMachine keyS ch).comp (Oracles.compressed P)

def keyProgramC {W : Type} (keyS : ProbComp P.KeyCoins)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    ProbOracleComp (KeyPorts P (W ⊕ Workspace P)) Bool :=
  readChallenge (fun ch => (((kernel keyS ch).host W).link Y))

theorem keyProgramC_oneRead {W : Type} (keyS : ProbComp P.KeyCoins)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (keyProgramC keyS Y) 1 :=
  readChallenge_once _

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem keyProgramC_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (law : ProbComp (Lattice.Challenge P)) (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    ((((Sender.keyWorld P law κ).run (keyProgramC keyS Y) (zeroExtend ψ (Wires.card (Workspace P)))) true).toReal) =
      keyTrial encS keyS κ Y ψ law := by
  rw [challenge_trial hpad encS keyS κ Y ψ law]
  unfold keyProgramC
  rw [readChallenge_run]
  rfl

variable [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

abbrev caller (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :=
  ProbOracleComp.simulate (senderCall (P := P))
    ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
      (Z.Reg κ)).link (Z κ z))

/-- The only advice belongs to the environment. The extra wires are initialized
to zero and run the four compressed local oracles. -/
def test (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg κ := (Z.Reg κ ⊕ A.Reg κ) ⊕ Workspace P
  wires _ := inferInstance
  init κ z := zeroExtend (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) (Wires.card (Workspace P))
  prog κ z := keyProgramC keyS (caller A Z κ z)

theorem test_adv (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :
    (Sender.KeyGame P keyS).adv (test keyS A Z) κ z =
      (Sender.KeyGame P keyS).adv (senderTest encS keyS A Z) κ z := by
  apply NNReal.eq
  simp only [QGame.adv, QWorld.dist,Game.coe_advantage,Game.coe_succProbability]
  let Y := caller A Z κ z
  let ψ := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))
  have eqn (law : ProbComp (Lattice.Challenge P)) :=
    (keyProgramC_run hpad encS keyS κ law Y ψ).trans (nativeKeyTrial encS keyS κ Y ψ law).symm
  exact congrArg abs (congrArg₂ (· - ·) (eqn _) (eqn _))

open OracleComp (IsQueryBounded IsCostBounded)

def testBudget (P : Params) (ck : ℕ) :=
  max (Fintype.card P.Row * ck + 4) (2 + 2 * Compact.ActiveReduction.reads P) * 4 + 3

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty P.RowPub] [Nonempty P.OutSeed] in
theorem fourBound : (Oracles.compressed P).IsBounded 3 := by
  let := Compact.mainNonempty P
  let := Compact.mainDecEq P
  have hm := Compact.compressedRO_bound P.Val (decode P.Addr) (Compact.mainEnc P)
  have hb := Compact.compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (Compact.bindEnc P)
  have hf := Compact.compressedRO_bound (fun _ : P.Flight1 => BitVec P.wb) (decode P.Flight1) (Oracles.firstEnc P)
  have hc := Compact.compressedRO_bound (fun _ : Digests P => P.Seed) (decode (Digests P)) (Oracles.seedEnc P)
  have left := QMachine.Parallel.isBounded_of_bounds (A := Compact.compressedMain P) (B := Compact.compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  have right := QMachine.Parallel.isBounded_of_bounds (A := Oracles.firstCompressed P) (B := Oracles.seedCompressed P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hf.2 hc.2
  have hfour := QMachine.Parallel.isBounded_of_bounds
    (A := Compact.Parallel.pair (Compact.compressedMain P) (Compact.compressedBind P))
    (B := Oracles.twoCompressed P) (a₀ := 0) (b₀ := 0)
    (QMachine.Parallel.init_bound (A := Compact.compressedMain P) (B := Compact.compressedBind P)
      (m := 0) (n := 0) (.pure _ _) (.pure _ _))
    (QMachine.Parallel.init_bound (A := Oracles.firstCompressed P) (B := Oracles.seedCompressed P)
      (m := 0) (n := 0) (.pure _ _) (.pure _ _)) left.2 right.2
  exact hfour

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty P.RowPub] in
theorem kernel_bound {keyS : ProbComp P.KeyCoins} {ck : ℕ} (hk : IsQueryBounded keyS ck)
    (ch : Lattice.Challenge P) : (kernel keyS ch).IsBounded (testBudget P ck) := by
  exact (sampleMachine_bound keyS hk ch).comp fourBound


def testPoly (P : Params) (ck : ℕ) (pA pZ : Polynomial ℕ) : Polynomial ℕ :=
  let t := Polynomial.C (testBudget P ck)
  1 + (t + countPoly pA pZ * (t + 1))

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem test_bound (keyS : ProbComp P.KeyCoins) {ck : ℕ} (hk : IsQueryBounded keyS ck)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) {pA pZ : Polynomial ℕ}
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) : (test keyS A Z).PolyBounded (testPoly P ck pA pZ) := by
  intro κ z
  have hY : IsQueryBounded (caller A Z κ z) ((countPoly pA pZ).eval κ) := by
    apply ProbOracleComp.isQueryBounded_simulate_withSamples
    · rintro (op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | x),e⟩)
      · exact IsCostBounded.query _
      · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
        · exact .pure _ _
        · exact IsCostBounded.query _
      · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
        · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
        · exact .pure _ _
      · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
    · rw [countPoly_eval]
      exact QMachine.isQueryBounded_host_link (QMachine.isBounded_liftRight _ _ (hA κ {0})) (hZ κ z)
  simp only [testPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one]
  refine (IsCostBounded.query _).bind (m := testBudget P ck + (countPoly pA pZ).eval κ * (testBudget P ck + 1)) fun ch => ?_
  apply ProbOracleComp.isQueryBounded_simulate_withSamples
  · rintro (op | ⟨i,_⟩)
    · exact IsCostBounded.query _
    · exact i.elim
  apply ProbOracleComp.isQueryBounded_simulate_withSamples
  · rintro (op | ⟨i,_⟩)
    · exact IsCostBounded.query _
    · exact i.elim
  exact QMachine.isQueryBounded_host_link (kernel_bound hk ch) hY

open QromOT.BatchOTq.Final.Batch169
section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referenceReduction (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (Final.switchDist (test (P := reference) keyS169 A Z)).PolyBounded (testPoly reference 1 pA pZ) ∧
    (senderGap (P := reference) encS169 keyS169 refSimConfig A Z κ z : ℝ) ≤
      (Final.MLWEGame.adv (Final.switchDist (test (P := reference) keyS169 A Z)) κ z / Final.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  constructor
  · intro k aux
    exact Final.isQueryBounded_liftReply _ (test_bound (P := reference) keyS169 keyS169_isQueryBounded A Z hA hZ k aux)
  have h := senderGap_le _ _ _ referenceSenderCase A Z pA pZ hA hZ κ z
  rw [← test_adv (P := reference) hpad169 encS169 keyS169 A Z κ z] at h
  exact h.trans_eq (congrArg (fun x : NNReal => (x : ℝ) + fsLoss ((countPoly pA pZ).eval κ) (1/2^41))
    (Final.keyGame_adv_eq_div keyS169 keyS169_eval _ κ z))
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactReduction (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (Soft169.Game.switchDist (test (P := compact) Soft169.keyS A Z)).PolyBounded (testPoly compact 1 pA pZ) ∧
    (senderGap (P := compact) Soft169.encS Soft169.keyS compactSimConfig A Z κ z : ℝ) ≤
      (Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (test (P := compact) Soft169.keyS A Z)) κ z / Soft169.Game.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  constructor
  · intro k aux
    exact Final.isQueryBounded_liftReply _ (test_bound (P := compact) Soft169.keyS (uniform_isQueryBounded Soft169.KeyCoins) A Z hA hZ k aux)
  have h := senderGap_le _ _ _ compactSenderCase A Z pA pZ hA hZ κ z
  rw [← test_adv (P := compact) (fun x => funext fun i => zmod2_add_self (x i)) Soft169.encS Soft169.keyS A Z κ z] at h
  exact h.trans_eq (congrArg (fun x : NNReal => (x : ℝ) + fsLoss ((countPoly pA pZ).eval κ) (1/2^41))
    (Soft169.Game.keyGame_adv_eq_div Soft169.keyS (ProbComp.eval_uniform Soft169.KeyCoins) _ κ z))
end

end QromOT.BatchOT.FS.KeyMemory
