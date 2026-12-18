import QromOT.Grouped.TrialBound

/-! # Corrupt sender, authenticated global execution

The tests in `keyLoss` are the actual column-switch distinguishers. The
caller query budget charges public evaluations by both the adversary
and the environment, including queries spanning multiple sessions.
It does not bound the execution time of those distinguishers.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open FS General.Realization.AsymFS Checkpoint
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open scoped Classical
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) [LocalCodec S.codec]
variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed]
    [Nonempty S.codec.Random] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
variable [Nonempty P.Seed] [Nonempty (CheckSlice P)] [Nonempty P.RowPub]
    (D : Translation S) (hp : ∀ v : P.Pad, v + v = 0)
    {d sec : ℕ} (M : OutputSpec P d)
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (Finset.univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P))

def senderError (S : Shape P) (d sec Q : ℕ) : ℝ :=
  (((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d) +
    Q * 2 / √(Fintype.card P.Pad)

include D hp M b hrate in
theorem sender_bound (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid {0} Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(E.realGame sid enc key {0} Y ρ true).toReal -
      (E.idealGame sid enc key {0} Y ρ true).toReal| ≤
      E.keyLoss sid enc key Y ρ (S.bits.symm 0) + senderError S d sec Q := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  let r := (S.receiverCoins key).eval.support_nonempty.choose
  refine (abs_sub_le _ _ _).trans (add_le_add (key_bound E sid enc key Y ρ _ hp) ?_)
  rw [real_trial E sid Y ρ r enc key hp ok,ideal_trial E sid Y ρ r key enc ok]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (trial_check E sid Y ρ key r hq M b hrate) (trial_write E sid Y ρ key r D hq))

include D hp M b hrate in
theorem corrupt_sender {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA)
    (n : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {0} Z n z) Q) :
    let ctx := joint A {0} Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {0} Z n z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.simulator sid enc key A) {0} Z n z true).toReal| ≤
      E.keyLoss sid enc key (ctx n z) (ctx.init n z) (S.bits.symm 0) + senderError S d sec Q := by
  dsimp only
  rw [real_exact,ideal_exact _ _ _ _ _ _ _ _ _ (by decide)]
  exact sender_bound E sid enc key D hp M b hrate _ _ (joint_allowed E sid {0} A Z n z) hq

end QromOT.BatchOT.Grouped.Shape.Encoding
