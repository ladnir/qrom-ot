import QromOT.Grouped.EightPacketTail
import QromOT.Grouped.SaltedEight

/-! # Receiver security for the authenticated global one-head execution -/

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
namespace Stop

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (enc : ProbComp Coins) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    {c : ℝ} (hc : 0 < c)

def fallback (k : Option S.KeysMsg) : S.KeysMsg := k.getD (fun _ => (0,(0,0)))

def fee (Q : ℕ) (δ : ℝ) (T : S.Book) (k : S.KeysMsg) :=
  charge coins T k (pickOrder T k) Q + 2 * δ

def maskLoss (S : Suite) (Q : ℕ) (c δ : ℝ) :=
  2 * ((Fintype.card S.G : ℝ) * (loss Q c + rareCost) + Q * 2 / √(Fintype.card Seed)) + 2 * δ

theorem fee_pos {δ : ℝ} (hδ : 0 ≤ δ) (T : S.Book) (k : S.KeysMsg) :
    0 ≤ fee Q δ T k := by
  unfold fee charge
  refine add_nonneg (mul_nonneg (by norm_num) (add_nonneg ?_ (by positivity))) (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg dist_nonneg

private theorem linear {X : Type} [Fintype X] (μ : PMF X) (f : X → ℝ) (v δ : ℝ) :
    average μ (fun x => 2 * (f x + v) + 2 * δ) = 2 * (average μ f + v) + 2 * δ := by
  simp only [average,mul_add,sum_add_distrib,← sum_mul,sum_toReal,one_mul]
  simp only [mul_sum,mul_left_comm]


include hq hc in
theorem before_mean (n : Nonce) (g : GlobalState S Sid) (f : S.Book → Strategy S)
    (base : Strategy S) {δ : ℝ} (hδ : 0 ≤ δ) :
    (𝔼 T, average (weight E sid (conceal T n) (f T) Y g ρ)
      (fun x => (x.map (fee Q δ T)).getD 0)) ≤ maskLoss S Q c δ := by
  let Z := viewPacket E sid n f Y {} g
  have hz := view_local (Ref := Ref) E sid n f base Y {} g hq
  refine le_trans (b := 𝔼 T, average (closed (Z T) ρ)
    (fun x => fee Q δ T (fallback x))) (expect_le_expect fun T _ => ?_) ?_
  · dsimp only [Z]
    rw [view_packet_closed]
    refine average_mono _ fun x => ?_
    cases x
    · exact fee_pos hδ _ _
    · exact le_rfl
  change (𝔼 T, average (closed (Z T) ρ) (fun x =>
    2 * ((∑ i, groupCharge T (fallback x) i) + Q * 2 / √(Fintype.card Seed)) + 2 * δ)) ≤ _
  simp only [linear,average_sum,expect_add_distrib,← mul_expect,
    expect_const univ_nonempty,expect_sum_comm]
  have e := sum_le_sum (s := univ) (fun i _ => group_mean Z ρ fallback hz hc i)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add e le_rfl) (by norm_num)) le_rfl

variable [Fintype Sid] {AQ AR : Type} {LA : ℕ → AQ → Type}

def receiverLoss (S : Suite) (Q : ℕ) (c δ : ℝ) :=
  4 * (Q * 2 / √(Fintype.card Nonce)) + LateSlots.cost S Q + maskLoss S Q c δ

include hc in
/-- The sampler discrepancy is the only distributional parameter. All query
charges use the joint adversary and environment, including the prefix. -/
theorem receiver_bound (key : ProbComp S.SK)
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {δ : ℝ}
    (near : dist (sampleCoins S enc) (pi (α := fun _ : S.G => Coins) (fun _ => coins)) ≤ δ)
    (h : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      receiverLoss S Q c δ := by
  refine (receiver_of_suffix E sid enc key A Z k z h (fun _ _ => fee Q δ)
    (fun _ _ _ _ _ => at_packet_near E sid enc pickOrder near Q)).trans ?_
  refine add_le_add le_rfl ?_
  unfold risk
  refine expect_le univ_nonempty fun w _ => expect_le univ_nonempty fun n _ =>
    expect_le univ_nonempty fun d _ => ?_
  exact before_mean E sid _ _ h hc n _ (fun T => actual T (tape enc n d).s)
    (actual (fun x => w (sid,x)) (tape enc n d).s) (dist_nonneg.trans near)

set_option exponentiation.threshold 35000

def senderCoins (e : ZMod (Fintype.card Coins) ≃ Coins) : ProbComp Coins :=
  fromBits e 33200 <$> ProbComp.uniform (Fin (2^33200))

include hc in
/-- The 33,200-bit per-group sampler, with its full two-endpoint cost. -/
theorem receiver_fair (key : ProbComp S.SK)
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) (e : ZMod (Fintype.card Coins) ≃ Coins)
    (hg : Fintype.card S.G ≤ 108)
    (h : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid)
        (simulator E sid (senderCoins e) A) {1} Z k z true).toReal| ≤
      receiverLoss S Q c ((2:ℝ)⁻¹ ^ 282) := by
  refine receiver_bound E sid (senderCoins e) hc key A Z k z ?_ h
  rw [sampled]
  simp only [senderCoins,ProbComp.eval_map,ProbComp.eval_uniform]
  have hb := Ring.batch (G := S.G) hg e
  rw [Subsingleton.elim (fun a b : S.G => Classical.propDecidable (a=b)) S.groupDec] at hb
  exact hb
end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
