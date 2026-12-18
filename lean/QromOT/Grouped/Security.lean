import QromOT.Grouped.BothHonest
import QromOT.Grouped.CorruptSender

/-! # Authenticated global batch OT with grouped choices

The reduction is pointwise in the context. The key terms below are advantages of
specified tests derived from that context, including its auxiliary input and advice.
The query cap counts public oracle evaluations in the joint caller. The theorem
places no bound on the runtime of the tests or simulator.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open QromOT.BatchOT.Global.AuthenticatedAbsorb
open FS General.Realization.AsymFS
open scoped Classical
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty S.codec.Random] [LocalCodec S.codec] [Disclosure S.codec]
    [Nonempty P.RowPub]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (hs : Transcript.SeedLaw S) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) (hp : ∀ v : P.Pad, v + v = 0)
    {d : ℕ} (M : OutputSpec P d)

variable [Nonempty P.Seed] [Nonempty (CheckSlice P)] {sec : ℕ}
    (D : Translation S)
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (Finset.univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P))

/-- The statistical and query losses, with the actual public-key tests. -/
def loss (d sec : ℕ) (C : Finset (Fin 2)) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (Q : ℕ) (c : ℝ) : ℝ :=
  if C = ∅ then E.honestError sid enc key H Y ρ Q
  else if C = {0} then E.keyLoss sid enc key Y ρ (S.bits.symm 0) + senderError S d sec Q
  else if C = {1} then Transcript.receiverError S H Q c
  else 0

/-- One simulator for each adversary, before the corruption set,
environment, execution index, input, query cap and cutoff are chosen. -/
def Reduction (d sec : ℕ) : Prop :=
  ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = E.simulator sid enc key A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
      (n : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ), 0 < c →
      let ctx := Global.AuthenticatedAbsorb.joint A C Z
      OracleComp.IsCostBounded (E.count _) (ctx n z) Q →
      |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A C Z n z true).toReal -
        (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z n z true).toReal| ≤
        E.loss sid enc key H d sec C (ctx n z) (ctx.init n z) Q c

include hs law both hp M D b hrate in
theorem global_reduction : E.Reduction sid enc key H d sec := by
  intro AQ AR LA A
  refine ⟨E.simulator sid enc key A,rfl,?_⟩
  intro C Z n z Q c hc
  dsimp only
  intro hq
  rcases splitC C with rfl|rfl|rfl|rfl
  · exact both_honest E sid enc key H hs law both hp M A Z n z hq
  · simp only [loss,show ({0} : Finset (Fin 2)) ≠ ∅ by decide,↓reduceIte]
    exact corrupt_sender E sid enc key D hp M b hrate A Z n z hq
  · simp only [loss,show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide,↓reduceIte]
    exact corrupt_receiver E sid enc key H hs law both hc A Z n z hq
  · rw [Both.exactExecution,sub_self,abs_zero]
    simp only [loss,show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,↓reduceIte,le_refl]

end QromOT.BatchOT.Grouped.Shape.Encoding
