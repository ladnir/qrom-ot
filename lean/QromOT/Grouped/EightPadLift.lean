import QromOT.Grouped.EightPadBound
import QromOT.Grouped.EightFair

/-! # Discharging the receiver's post-packet comparison -/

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

variable (a : ProbComp Coins) (orders : S.Book → S.KeysMsg → Order S)
    [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- The bound uses the actual sender tape distribution. -/
theorem at_packet (Q : ℕ) :
    AtPacket E sid a W Ref Q (fun _ _ T k => charge a.eval T k (orders T k) Q) := by
  intro n d T p ψ hq
  dsimp only
  rw [sampled]
  exact pointwise E sid T (tape a n d) (orders T p.key) p ψ a.eval d.2.2.2.1.property hq

theorem change_coins (T : S.Book) (t : Split.Local S) (p : Pending E W)
    (ψ : Device W Ref) (sim : Bool) (μ ν : PMF (S.G → Coins)) :
    |test E sid (draw μ) (actualScene t T sim) p ψ -
      test E sid (draw ν) (actualScene t T sim) p ψ| ≤ dist μ ν := by
  unfold test draw
  rw [average_bind,average_bind]
  apply FreshPad.change_law
  intro r
  simp only [average_bind,average_map,average_uniform]
  exact ⟨expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => ENNReal.toReal_nonneg)),
    expect_le univ_nonempty (fun _ _ => expect_le univ_nonempty
      (fun _ _ => toReal_apply_le_one _ _))⟩

/-- Move to the ideal sampler and back, charging the variation of the joint
group draw once for each endpoint. -/
theorem at_packet_near {δ : ℝ}
    (near : dist (sampleCoins S a) (pi (α := fun _ : S.G => Coins) (fun _ => coins)) ≤ δ)
    (Q : ℕ) :
    AtPacket E sid a W Ref Q
      (fun _ _ T k => charge coins T k (orders T k) Q + 2 * δ) := by
  intro n d T p ψ hq
  let t := tape a n d
  have m := pointwise E sid T t (orders T p.key) p ψ coins d.2.2.2.1.property hq
  have l := (change_coins E sid T t p ψ false _ _).trans near
  have r := (change_coins E sid T t p ψ true _ _).trans near
  rw [abs_sub_comm] at r
  dsimp only at m ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add l
    ((abs_sub_le _ _ _).trans (add_le_add m r))).trans (by linarith))

variable [Fintype Sid] {AQ AR : Type} {LA : ℕ → AQ → Type}

theorem receiver (key : ProbComp S.SK)
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    let J := joint A {1} Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid a key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid a A) {1} Z k z true).toReal| ≤
      4 * (Q * 2 / √(Fintype.card Nonce)) + LateSlots.cost S Q +
        risk E sid a (J k z) (J.init k z) (fun _ _ T x => charge a.eval T x (orders T x) Q) :=
  receiver_of_suffix E sid a key A Z k z hq _ (fun _ _ _ _ _ => at_packet E sid a orders Q)

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
