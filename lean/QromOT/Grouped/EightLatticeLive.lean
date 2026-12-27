import QromOT.Grouped.EightLattice
import QromOT.Grouped.EightKeyLive

/-! # From native executions to explicit lattice tests and statistical gaps -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite} {Sid W Ref : Type} [Fintype Sid] [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK)
    [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def publicGap :=
  |(unkeyed enc (publicRun E sid Y ρ false) true).toReal -
    (unkeyed enc (publicRun E sid Y ρ true) true).toReal|

variable [Fintype S.SK] {AQ AR : Type} {LA : ℕ → AQ → Type}

theorem honest_switch (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A ∅ Z
    let fee := fun b => passiveFee enc key (publicRun E sid (J k z) (J.init k z) b)
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A ∅ Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (Honest.simulator E sid enc key A)
        ∅ Z k z true).toReal| ≤
      2 * Honest.decoderError E sid enc key + fee false + fee true +
        publicGap E sid enc (J k z) (J.init k z) := by
  let J := joint A ∅ Z
  let p := fun b => ((Honest.tapes E enc key).bind (pass E sid (J k z) (J.init k z) b) true).toReal
  let u := fun b => (unkeyed enc (publicRun E sid (J k z) (J.init k z) b) true).toReal
  have step (b : Bool) : |p b - u b| = passiveFee enc key (publicRun E sid (J k z) (J.init k z) b) :=
    passive_switch E sid enc key _ _ b
  refine (Honest.honest_reduction E sid enc key A Z k z).trans ?_
  let d := Honest.decoderError E sid enc key
  change d + |p false - p true| + d ≤ _
  dsimp only
  rw [← step false,← step true]
  change _ ≤ 2*d + |p false - u false| + |p true - u true| + |u false - u true|
  linarith only [abs_sub_le (p false) (u false) (p true),
    abs_sub_le (u false) (u true) (p true),abs_sub_comm (p true) (u true)]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame

namespace QromOT.BatchOT.Grouped.Eight.Lattice
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open Suite Suite.Encoding Suite.Encoding.KeyGame QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite} {dec : Decoder} {Sid W Ref : Type} [Fintype Sid] [DecidableEq Sid]
    (E : (suite S dec).Encoding Sid) (sid : Sid) (enc : ProbComp Coins)
    [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def senderTests := tests S dec (context enc key (adversarial E sid Y ρ))
  {0} (Finset.univ.erase 0).toList

theorem seven : (senderTests E sid enc Y ρ).length = 7 := test_count _ _ _ _

def passiveTest (fake : Bool) : Instance S.G → PMF Bool :=
  Switch.test (S := suite S dec) key (context enc key (visible (publicRun E sid Y ρ fake))) ∅ 0

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

theorem sender_mlwe (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A {0} Z
    let run := adversarial E sid (J k z) (J.init k z)
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {0} Z k z true).toReal -
      (expanded enc key run true).toReal| ≤
        ((senderTests E sid enc (J k z) (J.init k z)).map (gap (G := S.G))).sum := by
  refine (KeyGame.sender_switch E sid enc key A Z k z).trans_eq ?_
  exact fees S dec _ _ _

theorem honest_mlwe (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A ∅ Z
    let t := passiveTest E sid enc (J k z) (J.init k z)
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A ∅ Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (Honest.simulator E sid enc key A)
        ∅ Z k z true).toReal| ≤
      2 * Honest.decoderError E sid enc key + gap (G := S.G) (t false) + gap (G := S.G) (t true) +
        publicGap E sid enc (J k z) (J.init k z) := by
  refine (KeyGame.honest_switch E sid enc key A Z k z).trans_eq ?_
  dsimp only [passiveFee,passiveTest]
  rw [fee S dec,fee S dec]

end QromOT.BatchOT.Grouped.Eight.Lattice
