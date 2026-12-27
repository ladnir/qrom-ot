import QromOT.Grouped.EightPublicAttach
import QromOT.Grouped.EightLatticeLive
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
open Transcript.MaskGame.Stop (sampleCoins senderCoins sampled)
open QromOT.BatchOT.Grouped.Eight.Ring
variable (enc : ProbComp Coins) (fake : Bool) (v : Bits S.n) (s : S.TapeS)

local instance tapeFinite : Fintype S.TapeS :=
  Fintype.ofInjective (fun s : S.TapeS => (s.ξ,s.η,s.coins,s.difference,s.ζ))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp_all)

theorem uniform_score (F : S.Book → S.KeysMsg → PMF Bool) :
    (Switch.uniform F true).toReal = 𝔼 k, 𝔼 T, (F T k true).toReal := by
  simp only [Switch.uniform,Transcript.mean_draw]
  conv_rhs =>
    arg 2; ext k; rw [fresh_program k (fun T => (F T k true).toReal)]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun T _ => ?_
  exact expect_comm ..

def experiment (k : S.KeysMsg) (T : S.Book) (b : S.G → Digit) :=
  let H := replyAt T s k
  value sid E Y ρ B T (mode fake (adaptive T s k H.2.1 v H.1 H.2.2 b))

theorem at_rest (ok : E.allowed sid ∅ Y) :
    (𝔼 b, (Switch.uniform (KeyGame.publicRun E sid Y ρ fake (B,b,v,s)) true).toReal) =
      𝔼 k, 𝔼 T, 𝔼 b, experiment sid E Y ρ B fake v s k T b := by
  simp_rw [uniform_score]
  rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun T _ => expect_congr rfl fun b _ => ?_
  unfold KeyGame.publicRun
  dsimp only
  rw [delivered sid E Y ρ B T ok]
  rfl

variable {l : ℕ} (M : SenderGame.OutputSpec S l)

include M in
theorem at_coins (ho : S.π s.difference = 1) :
    (𝔼 k, 𝔼 T, 𝔼 b, experiment sid E Y ρ B fake v s k T b) =
      𝔼 b, 𝔼 k, 𝔼 T, value sid E Y ρ B T (plain T s k (v,linear S v b) (data S fake)) := by
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun T _ => ?_
  exact remove_choice sid E Y ρ B T s k _ v _ _ fake M (by
    simp only [replyAt,respond,map_add,ho,even,add_zero])

variable [Fintype Sid]
theorem uniform_side (ok : E.allowed sid ∅ Y) :
    (KeyGame.unkeyed enc (KeyGame.publicRun E sid Y ρ fake) true).toReal =
      𝔼 B, average (KeyGame.remaining enc S).eval (fun r =>
        𝔼 k, 𝔼 T, 𝔼 b, experiment sid E Y ρ B fake r.1 r.2 k T b) := by
  simp only [KeyGame.unkeyed,KeyGame.side,PMF.bind_bind,PMF.bind_map,
    Transcript.mean_draw]
  refine expect_congr rfl fun B _ => ?_
  let F := fun b (r : KeyGame.Rest S) =>
    (Switch.uniform (KeyGame.publicRun E sid Y ρ fake (B,b,r)) true).toReal
  have e := average_comm (𝒰 (S.G → Digit)) (KeyGame.remaining enc S).eval F
  simp only [average_uniform,F] at e
  simp_rw [bind_apply_toReal]
  refine e.trans ?_
  exact congrArg _ (funext fun r => at_rest sid E Y ρ B fake r.1 r.2 ok)

private theorem pureAvg {X : Type} [Fintype X] (x : X) (f : X → ℝ) :
    average (PMF.pure x) f = f x := by
  simp [average,PMF.pure_apply,apply_ite ENNReal.toReal,ite_mul]

private theorem meanAcross {X A : Type} [Fintype A] [Fintype X] [Nonempty X]
    (p : PMF A) (f : A → X → ℝ) :
    (average p fun c => 𝔼 x, f c x) = 𝔼 x, average p (fun c => f c x) := by
  simpa only [average_uniform] using average_comm p (𝒰 X) f

private theorem swapTwo {X A D : Type} [Fintype A] [Fintype X] [Nonempty X] [Fintype D]
    (p : PMF A) (f : A → D → X → ℝ) :
    (average p fun c => 𝔼 a, 𝔼 x, f c a x) = 𝔼 x, average p (fun c => 𝔼 a, f c a x) := by
  rw [← meanAcross]
  exact congrArg _ (funext fun _ => expect_comm ..)

def holder (S : Suite) (ξ : Nonce) (η ζ : Salt) : S.TapeS :=
  ⟨ξ,η,coins.support_nonempty.some |> Function.const S.G,S.one,ζ⟩

include M in
theorem unkeyed_eq (ok : E.allowed sid ∅ Y) :
    (KeyGame.unkeyed enc (KeyGame.publicRun E sid Y ρ fake) true).toReal =
      𝔼 B, 𝔼 v, 𝔼 ξ, 𝔼 η, 𝔼 ζ, 𝔼 b, 𝔼 k,
        score sid E Y ρ B (holder S ξ η ζ) k (v,linear S v b) (data S fake) (sampleCoins S enc) := by
  rw [uniform_side sid E Y ρ enc fake ok]
  simp only [KeyGame.remaining,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    average_bind,pureAvg,average_uniform]
  refine expect_congr rfl fun B _ => expect_congr rfl fun v _ => expect_congr rfl fun ξ _ =>
    expect_congr rfl fun η _ => ?_
  rw [swapTwo]
  refine expect_congr rfl fun ζ _ => ?_
  have stage (c : S.G → Coins) (a : Odd S) := at_coins sid E Y ρ B fake v
    ⟨ξ,η,c,a.val,ζ⟩ M a.property
  simp_rw [stage]
  rw [swapTwo]
  refine expect_congr rfl fun b _ => ?_
  rw [swapTwo]
  refine expect_congr rfl fun k _ => ?_
  rw [swapTwo]
  refine expect_congr rfl fun T _ => ?_
  rw [meanAcross]
  rfl

set_option exponentiation.threshold 35000
include M in
theorem public_gap (ok : E.allowed sid ∅ Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (e : ZMod (Fintype.card Coins) ≃ Coins) (hg : Fintype.card S.G ≤ 108) :
    KeyGame.publicGap E sid (senderCoins e) Y ρ ≤ loss S Q ((2:ℝ)⁻¹ ^ 282) := by
  have near : dist (sampleCoins S (senderCoins e)) (mu S) ≤ (2:ℝ)⁻¹ ^ 282 := by
    rw [sampled]
    simp only [senderCoins,ProbComp.eval_map,ProbComp.eval_uniform]
    have hb := Ring.batch (G := S.G) hg e
    rw [Subsingleton.elim (fun a b : S.G => Classical.propDecidable (a=b)) S.groupDec] at hb
    exact hb
  unfold KeyGame.publicGap
  rw [unkeyed_eq sid E Y ρ _ false M ok,unkeyed_eq sid E Y ρ _ true M ok]
  exact avg_le fun B => avg_le fun v => avg_le fun ξ => avg_le fun η =>
    avg_le fun ζ => avg_le fun b => avg_le fun k =>
      fixed_gap sid E Y ρ B (holder S ξ η ζ) k (v,linear S v b) hq near M

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
