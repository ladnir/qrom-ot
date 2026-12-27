import QromOT.Grouped.EightSlotCost

/-! # The hidden-slot comparison in the initialized global execution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

variable (g : GlobalState S Sid)

theorem separate (f : Trial S) :
    compare E sid enc Y ρ f = (𝒰 (Base S Sid)).bind fun b =>
      (shared (S := S) enc).eval.bind fun t => (𝒰 S.Book).bind fun T =>
        playAt E sid Y ρ f (Encoding.fresh sid b (fun x => b (sid,x))) T t := by
  unfold compare
  rw [setup_law]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [PMF.bind_comm (shared (S := S) enc).eval]
  refine congrArg (PMF.bind _) (funext fun T => ?_)
  rw [local_fresh]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  dsimp only [playAt]
  rw [compile_foreign sid E _ _ _ (foreign_fresh sid b T (fun x => b (sid,x)))]

def blankTape (S : Suite) (ξ : Nonce) (coins : S.G → Coins) (h : Digest) : Split.Local S :=
  {s := ⟨ξ,0,coins,0,0⟩, h, noise := 0, pads := 0}

def sampleScore (f : Trial S) :=
  (((shared (S := S) enc).eval.bind fun t => (𝒰 S.Book).bind fun T =>
    playAt E sid Y ρ f g T t) true).toReal

omit [Fintype Sid] in
theorem sample_eq (f : Trial S) :
    sampleScore E sid enc Y ρ g f =
      𝔼 ξ, average (QromOT.BatchOTq.samplePi (ι := S.G) enc).eval fun coins =>
        𝔼 h, fixed sid E Y ρ g (blankTape S ξ coins h) f := by
  unfold sampleScore
  simp only [shared,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind]
  rw [mean_draw]
  refine expect_congr rfl fun ξ _ => ?_
  rw [PMF.bind_comm,bind_apply_toReal]
  refine congrArg (average _) (funext fun coins => ?_)
  simp only [mean_draw]
  unfold fixed
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun n _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun m _ => ?_
  rw [expect_comm]
  rfl

theorem comparison {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(compare E sid enc Y ρ translated true).toReal -
      (compare E sid enc Y ρ split true).toReal| ≤ cost S Q := by
  rw [separate,separate,mean_draw,mean_draw]
  refine avg_le fun b => ?_
  let G := Encoding.fresh sid b (fun x => b (sid,x))
  change |sampleScore E sid enc Y ρ G translated - sampleScore E sid enc Y ρ G split| ≤ _
  rw [sample_eq,sample_eq]
  refine avg_le fun ξ => average_gap_le _ fun coins => avg_le fun h => ?_
  exact fixed_bound sid E Y ρ G (blankTape S ξ coins h) hq

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- The mask switch is the only remaining comparison in the receiver execution. -/
theorem receiver_mask_only (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    let J := joint A {1} Z
    let p := fun f => (compare E sid enc (J k z) (J.init k z) f true).toReal
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      2 * (Q * 2 / √(Fintype.card Nonce)) +
        (|p programmed - p translated| +
          cost S Q) := by
  refine (receiver_bound E sid enc key A Z k z hq).trans (add_le_add le_rfl ?_)
  exact (abs_sub_le _ _ _).trans
    (add_le_add le_rfl (comparison E sid enc _ ((joint A {1} Z).init k z) hq))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
