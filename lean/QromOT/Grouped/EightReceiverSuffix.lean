import QromOT.Grouped.EightStopLift

/-! # One packet-dependent charge for the two mask differences -/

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

/-- The odd sender differences form exactly one half of the label space. -/
theorem odd_size (S : Suite) : Fintype.card (Odd S) = 2^271 := by
  let e : Odd S × Bit ≃ Seed := {
    toFun := fun x => x.1.val + x.2 • S.one
    invFun := fun y =>
      (⟨y + (S.π y + 1) • S.one, by
        rw [map_add,map_smul,S.odd,smul_eq_mul,mul_one,← add_assoc,zmod2_add_self,zero_add]⟩,
        S.π y + 1)
    left_inv := by
      rintro ⟨⟨d,hd⟩,a⟩
      have h : S.π (d + a • S.one) + 1 = a := by
        rw [map_add,map_smul,S.odd,smul_eq_mul,mul_one,hd,add_comm 1,add_assoc,zmod2_add_self,add_zero]
      refine Prod.ext (Subtype.ext ?_) h
      change d + a • S.one + (S.π (d + a • S.one) + 1) • S.one = d
      rw [h,add_assoc,add_self_eq_zero_of_zmod2,add_zero]
    right_inv := fun y => by
      change y + (S.π y + 1) • S.one + (S.π y + 1) • S.one = y
      rw [add_assoc,add_self_eq_zero_of_zmod2,add_zero] }
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Bit,Seed,Bits,Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
  omega

variable {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)


abbrev Charge (S : Suite) := Nonce → Extra S → S.Book → S.KeysMsg → ℝ

/-- A single suffix test compares the actual masks with the anticipated
tweak. Both use the same fresh shift and pad tables. No independent-pad
experiment or choice of retained digit appears in this obligation. -/
def actualScene (t : Split.Local S) (T : S.Book) (sim : Bool) :=
  scene (fun _ _ _ => 0) sim t T false

omit [Fintype Sid] in
theorem actual_point (g : GlobalState S Sid) (t : Split.Local S) (sim : Bool) :
    point sid E Y ρ g (sampleCoins S enc) (fun _ _ _ => 0) sim t false =
      𝔼 T, prob E sid (conceal T t.s.ξ) Y g ρ (draw (sampleCoins S enc)) (actualScene t T sim) :=
  point_eq ..

def AtPacket (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Q : ℕ) (ε : Charge S) : Prop :=
  ∀ n d T (p : Pending E W) (ψ : Device W Ref), Bounded E Q (.inr p) →
    let scoreAt := fun sim => test E sid (draw (sampleCoins S enc))
      (actualScene (tape enc n d) T sim) p ψ
    |scoreAt false - scoreAt true| ≤ ε n d T p.key

theorem masked {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (ε : Charge S)
    (hε : AtPacket E sid enc W Ref Q ε) :
    |(compare E sid enc Y ρ (early false) true).toReal -
     (compare E sid enc Y ρ (early true) true).toReal| ≤ risk E sid enc Y ρ ε := by
  have h (s : Bool) := value_eq E sid enc Y ρ (fun _ _ _ => 0) s false
  simp only [Bool.false_eq_true,↓reduceIte,expect_const univ_nonempty] at h
  rw [h,h]
  refine weightedMean fun c => weightedMean fun n => weightedMean fun d => ?_
  rw [actual_point,actual_point]
  refine weightedMean fun T => ?_
  exact of_suffix E sid _ _ Y _ ρ _ hq _ _ _ (hε n d T)

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- The initial oracle and final delivered game are CSLib's own executions.
The remaining mask charge is averaged under the first-packet distribution,
including all quantum queries up to the first response. -/
theorem receiver_of_suffix (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q)
    (ε : Charge S)
    (hε : ∀ (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref],
      AtPacket E sid enc W Ref Q ε) :
    let J := joint A {1} Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      4 * (Q * 2 / √(Fintype.card Nonce)) + cost S Q +
        risk E sid enc (J k z) (J.init k z) ε := by
  have p := receiver_mask_only E sid enc key A Z k z hq
  have u := prefix_bound sid E _ ((joint A {1} Z).init k z) enc hq false
  have v := prefix_bound sid E _ ((joint A {1} Z).init k z) enc hq true
  have m := masked E sid enc _ ((joint A {1} Z).init k z) hq ε (hε _ _)
  simp only [side,Bool.false_eq_true,↓reduceIte] at u v
  rw [abs_sub_comm] at u
  dsimp only at p ⊢
  refine p.trans ((add_le_add le_rfl (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add u
      ((abs_sub_le _ _ _).trans (add_le_add m v)))) le_rfl)).trans ?_)
  linarith
end Stop

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
