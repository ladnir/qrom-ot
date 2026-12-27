import QromOT.Grouped.EightMaskPrefix

/-! # From the two UC executions to discarded-pad comparisons -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
open LateSlots
variable {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)


private theorem swap {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (μ : PMF B)
    (f : A → B → ℝ) :
    (𝔼 v, average μ (f v)) = average μ (fun x => 𝔼 v, f v x) := by
  simpa only [average_uniform] using average_comm (uniformOfFintype A) μ f

variable (b : Retain S)

def intermediate (sim : Bool) :=
  𝔼 v, (compare E sid enc Y ρ (freshPads b sim v) true).toReal

/-- The retained digit can depend on the whole table and the first packet.
The two sides share the same rule for choosing it. -/
theorem middle :
    intermediate E sid enc Y ρ b false = intermediate E sid enc Y ρ b true := by
  have move (sim : Bool) :
      intermediate E sid enc Y ρ b sim =
      𝔼 c : Base S Sid, 𝔼 ξ, average (QromOT.BatchOTq.samplePi (ι := S.G) enc).eval fun r =>
        𝔼 h, 𝔼 v, fixed sid E Y ρ (Encoding.fresh sid c (fun x => c (sid,x)))
          (blankTape S ξ r h) (freshPads b sim v) := by
    unfold intermediate
    conv_lhs => arg 2; ext v; rw [LateSlots.separate E sid enc Y ρ,mean_draw]
    rw [expect_comm]
    refine expect_congr rfl fun c _ => ?_
    let G := Encoding.fresh sid c (fun x => c (sid,x))
    change (𝔼 v, sampleScore E sid enc Y ρ G (freshPads b sim v)) = _
    simp_rw [sample_eq]
    rw [expect_comm]
    refine expect_congr rfl fun ξ _ => ?_
    rw [swap]
    exact congrArg (average _) (funext fun r => expect_comm ..)
  rw [move,move]
  refine expect_congr rfl fun c _ => expect_congr rfl fun ξ _ =>
    congrArg (average _) (funext fun r => expect_congr rfl fun h _ => ?_)
  unfold fixed
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun η _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun ζ _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun e _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun T _ => ?_
  let t := pads (noise (diff (salts (blankTape S ξ r h) η ζ) e) w) p
  exact exact_middle sid E Y ρ (Encoding.fresh sid c (fun x => c (sid,x)))
    (conceal T ξ) T t b e.property

/-- One comparison for each mask difference. The joint caller and its
initial quantum state are identical in the two experiments. -/
def padGap (sim : Bool) :=
  |(compare E sid enc Y ρ (early sim) true).toReal - intermediate E sid enc Y ρ b sim|

theorem mask_bound {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(compare E sid enc Y ρ programmed true).toReal -
      (compare E sid enc Y ρ translated true).toReal| ≤
      2 * (Q * 2 / √(Fintype.card Nonce)) +
      (padGap E sid enc Y ρ b false + padGap E sid enc Y ρ b true) := by
  have l := prefix_bound sid E Y ρ enc hq false
  have r := prefix_bound sid E Y ρ enc hq true
  simp only [side,Bool.false_eq_true,↓reduceIte] at l r
  unfold padGap
  rw [middle]
  exact (abs_sub_le _ (intermediate E sid enc Y ρ b true) _).trans (by
    rw [abs_sub_comm (intermediate _ _ _ _ _ _ true)]
    have a := abs_sub_le (compare E sid enc Y ρ programmed true).toReal
      (compare E sid enc Y ρ (early false) true).toReal (intermediate E sid enc Y ρ b true)
    have d := abs_sub_le (compare E sid enc Y ρ translated true).toReal
      (compare E sid enc Y ρ (early true) true).toReal (intermediate E sid enc Y ρ b true)
    rw [abs_sub_comm] at l r
    linarith only [l,r,a,d])

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

theorem receiver_pad_bound (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    let J := joint A {1} Z
    let gap := padGap E sid enc (J k z) (J.init k z) b
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      4 * (Q * 2 / √(Fintype.card Nonce)) + cost S Q + gap false + gap true := by
  have h := receiver_mask_only E sid enc key A Z k z hq
  have m := mask_bound E sid enc _ ((joint A {1} Z).init k z) b hq
  dsimp only at h ⊢
  linarith only [h,m]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
