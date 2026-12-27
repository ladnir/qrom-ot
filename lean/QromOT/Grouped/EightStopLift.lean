import QromOT.Grouped.EightRefresh

/-! # The packet-weighted receiver bound in the global UC game -/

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
namespace Stop

private theorem exchangeMean {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (μ : PMF B)
    (f : A → B → ℝ) :
    (𝔼 v, average μ (f v)) = average μ (fun x => 𝔼 v, f v x) := by
  simpa only [average_uniform] using average_comm (𝒰 A) μ f

private theorem shuffle {V C N R D X : Type}
    [Fintype V] [Nonempty V] [Fintype C] [Fintype N] [Fintype R]
    [Fintype D] [Nonempty D] [Fintype X] (μ : PMF R) (f : V → C → N → R → D → X → ℝ) :
    (𝔼 v, 𝔼 c, 𝔼 n, average μ fun r => 𝔼 d, 𝔼 x, f v c n r d x) =
      𝔼 c, 𝔼 n, 𝔼 d, average μ fun r => 𝔼 x, 𝔼 v, f v c n r d x := by
  rw [expect_comm]
  refine expect_congr rfl fun c _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun n _ => ?_
  rw [exchangeMean]
  conv_rhs => rw [exchangeMean]
  refine congrArg (average _) (funext fun r => ?_)
  rw [expect_comm]
  exact expect_congr rfl fun d _ => expect_comm ..

abbrev Extra (S : Suite) := Digest × Salt × Salt × Odd S × (S.J → Bit) × (Fin S.n → Msg)

def seedTape (n : Nonce) (d : Extra S) (r : S.G → Coins) :=
  pads (noise (diff (salts (blankTape S n r d.1) d.2.1 d.2.2.1) d.2.2.2.1)
    d.2.2.2.2.1) d.2.2.2.2.2

def sampleCoins (S : Suite) (enc : ProbComp Coins) := (QromOT.BatchOTq.samplePi (ι := S.G) enc).eval
def tape (enc : ProbComp Coins) (n : Nonce) (d : Extra S) :=
  seedTape n d (sampleCoins S enc).support_nonempty.some

variable {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)


variable (b : Retain S) (sim : Bool)

def value (z : Bool) :=
  𝔼 c : Base S Sid, 𝔼 n, 𝔼 d : Extra S,
    point sid E Y ρ (Encoding.fresh sid c (fun x => c (sid,x)))
      (sampleCoins S enc) b sim (tape enc n d) z

theorem value_eq (z : Bool) :
    (𝔼 v, (compare E sid enc Y ρ (if z then freshPads b sim v else early sim) true).toReal) =
      value E sid enc Y ρ b sim z := by
  let F := fun v => if z then freshPads b sim v else early sim
  let G := fun c : Base S Sid => Encoding.fresh sid c (fun x => c (sid,x))
  let f := fun v c n r (d : Extra S) T =>
    played sid E Y ρ (G c) T (seedTape n d r) (F v)
  refine Eq.trans ?_ (shuffle (sampleCoins S enc) f)
  refine expect_congr rfl fun v _ => ?_
  rw [LateSlots.separate,mean_draw]
  refine expect_congr rfl fun c _ => ?_
  change sampleScore E sid enc Y ρ (G c) (F v) = _
  rw [sample_eq]
  simp only [Extra,QromOT.BatchOTq.expect_prod]
  rfl

theorem gap_eq :
    padGap E sid enc Y ρ b sim =
      |value E sid enc Y ρ b sim false - value E sid enc Y ρ b sim true| := by
  rw [← value_eq,← value_eq]
  simp only [Bool.false_eq_true,↓reduceIte,expect_const univ_nonempty]
  rfl

def risk (ε : Nonce → Extra S → S.Book → S.KeysMsg → ℝ) :=
  𝔼 c : Base S Sid, 𝔼 n, 𝔼 d : Extra S, 𝔼 T,
    average (weight E sid (conceal T n) (actual T (tape enc n d).s) Y
      (Encoding.fresh sid c (fun x => c (sid,x))) ρ)
        (fun x => (x.map (ε n d T)).getD 0)

theorem weightedMean {A : Type} [Fintype A] [Nonempty A] {u v c : A → ℝ}
    (h : ∀ a, |u a - v a| ≤ c a) : |(𝔼 a, u a) - (𝔼 a, v a)| ≤ 𝔼 a, c a := by
  simpa only [average_uniform] using weighted (𝒰 A) h

theorem gap_bound {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (ε : Nonce → Extra S → S.Book → S.KeysMsg → ℝ)
    (ok : ∀ n d T, SuffixBound sid E (sampleCoins S enc) b sim (tape enc n d) W Ref Q T (ε n d T)) :
    padGap E sid enc Y ρ b sim ≤ risk E sid enc Y ρ ε := by
  rw [gap_eq]
  refine weightedMean fun c => weightedMean fun n => weightedMean fun d => ?_
  exact point_bound sid E Y ρ (Encoding.fresh sid c (fun x => c (sid,x))) _ _ _ _ hq _ (ok n d)
end Stop

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
