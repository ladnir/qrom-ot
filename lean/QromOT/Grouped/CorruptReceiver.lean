import QromOT.Grouped.Chain
/-! # The corrupt-receiver comparison for authenticated global execution

The query count includes the joint caller. The simulator programs the
actual packet digest at the first key message and obtains only the
selected outputs at the correction used for delivery.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 400000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)

variable [Nonempty (Odd P)] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]
  [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable [∀ z, Nonempty (S.Value z)] (h : BitVec P.wb)

open Checkpoint (mean_draw ambient)

theorem start_exact :
    (((𝒰 S.Table).bind fun T =>
      (S.senderCoins enc).eval.bind (realCase T sid E Y ρ g)) true).toReal =
      start enc sid E Y ρ g := by
  rw [mean_draw]
  simp only [bind_apply_toReal]
  exact across (S.senderCoins enc).eval (fun T s =>
    score sid E Y ρ g (fun _ => T) (actual T s))

theorem finish_exact :
    (((𝒰 S.Table).bind fun T =>
      (S.senderCoins enc).eval.bind (idealCase T sid E Y ρ g)) true).toReal =
      𝔼 a, finish enc sid E Y ρ g a := by
  rw [mean_draw]
  simp only [bind_apply_toReal (S.senderCoins enc).eval,idealCase,mean_draw]
  unfold finish mean
  rw [across]
  refine Eq.trans (across (S.senderCoins enc).eval (fun T s =>
    𝔼 a, 𝔼 y, 𝔼 p, score sid E Y ρ g (ordinary T s a) (masked T s a y p))) ?_
  refine congrArg _ (funext fun s => ?_)
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  simp_rw [idealScore]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun T _ => expect_comm ..

instance binary_disclosure (P : Params) : Disclosure (binary P).codec := direct_disclosure _

instance four_disclosure (P : Params) {G U : Type} [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Layout.Pad U)
    (eG : G ≃ Fin (Fintype.card G)) (eC : P.Check ≃ Fin (Fintype.card P.Check)) :
    Disclosure (four P idx e eG eC).codec := masked_disclosure _ _

theorem seed_binary (P : Params) : SeedLaw (binary P) := by
  have : Subsingleton (binary P).codec.Random := inferInstanceAs (Subsingleton Unit)
  exact direct_seed

theorem seed_four (P : Params) {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
    (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Layout.Pad U)
    (eG : G ≃ Fin (Fintype.card G)) (eC : P.Check ≃ Fin (Fintype.card P.Check)) :
    SeedLaw (four P idx e eG eC) :=
  bijective_seed (S := four P idx e eG eC) (Function.bijective_id (α := P.L))

end Transcript

open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript
  (SeedLaw receiverError chain real_global ideal_global start_exact finish_exact)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Fintype Sid] [∀ z, Nonempty (S.Value z)] [Nonempty P.OutSeed] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty S.codec.Random] [LocalCodec S.codec] [Disclosure S.codec]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (hs : SeedLaw S) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) {c : ℝ} (hc : 0 < c)
include hs law both hc in
theorem receiver_bound (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid {1} Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(E.realGame sid enc key {1} Y ρ true).toReal -
      (E.idealGame sid enc key {1} Y ρ true).toReal| ≤ receiverError S H Q c := by
  obtain ⟨d,hd⟩ := (Classical.ofNonempty : {δ : P.L // P.π δ = 1})
  have : Nonempty (PadSwap.Shift P.L) := ⟨d,by rintro rfl; simp at hd⟩
  rw [real_global sid E Y ρ ok enc key,ideal_global sid E Y ρ ok enc key]
  refine Checkpoint.common _ fun b => ?_
  rw [start_exact,finish_exact]
  exact chain enc sid E Y ρ _ hq H hs law both hc

include hs law both hc in
theorem corrupt_receiver {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (n : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (QromOT.BatchOT.Global.AuthenticatedAbsorb.joint A {1} Z n z) Q) :
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z n z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.simulator sid enc key A) {1} Z n z true).toReal| ≤
      receiverError S H Q c := by
  rw [real_exact,ideal_exact _ _ _ _ _ _ _ _ _ (by decide)]
  exact receiver_bound E sid enc key H hs law both hc _ _ (joint_allowed E sid {1} A Z n z) hq

end QromOT.BatchOT.Grouped.Shape.Encoding
