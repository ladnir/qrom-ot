import QromOT.Grouped.EightOrder

/-! # Adaptive programming bound in the initialized receiver game

The comparison charges coherent queries by the joint adversary and environment.
The session is allowed to end before any request reaches the honest sender. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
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


private theorem common {X : Type} [Fintype X] (μ : PMF X) {f h : X → PMF Bool} {δ : ℝ}
    (hb : ∀ x, |(f x true).toReal - (h x true).toReal| ≤ δ) :
    |(μ.bind f true).toReal - (μ.bind h true).toReal| ≤ δ := by
  rw [bind_apply_toReal,bind_apply_toReal]
  exact average_gap_le μ hb

theorem mean_draw {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((𝒰 α).bind f) true).toReal = 𝔼 x, (f x true).toReal := by
  rw [bind_apply_toReal]
  exact average_uniform _


private noncomputable instance senderFinite : Fintype S.TapeS :=
  Fintype.ofInjective (fun s : S.TapeS => (s.ξ,s.η,s.coins,s.difference,s.ζ))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp_all)

theorem programmed_bound {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(compare E sid enc Y ρ plain true).toReal -
      (compare E sid enc Y ρ programmed true).toReal| ≤
        2 * (Q * 2 / √(Fintype.card Nonce)) := by
  rw [reorder E sid enc Y ρ plain (by intros; rfl),
    reorder E sid enc Y ρ programmed (by intros; rfl)]
  refine common _ (fun b => common _ (fun s => ?_))
  simp only [ordered,mean_draw,playAt,plain,programmed,resample,expect_const univ_nonempty]
  exact digest sid E Y ρ (Encoding.fresh sid b (fun x => b (sid,x))) s hq

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- The reduction isolates the remaining label-hiding comparison after
one digest write. The query bound is on the composed caller. -/
theorem receiver_bound (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    let J := joint A {1} Z
    let game := compare E sid enc (J k z) (J.init k z)
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      2 * (Q * 2 / √(Fintype.card Nonce)) +
        |(game programmed true).toReal - (game split true).toReal| := by
  obtain ⟨a,b⟩ := Prod.mk.inj (receiver_reduction E sid enc key A Z k z)
  dsimp only
  rw [a,b]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (programmed_bound E sid enc _ ((joint A {1} Z).init k z) hq) le_rfl)

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
