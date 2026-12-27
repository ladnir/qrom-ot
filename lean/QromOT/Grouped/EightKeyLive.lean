import QromOT.Grouped.EightKeyGame

/-! # Applying the key changes to the authenticated games -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000


open QromOT.BatchOTq
variable {S : Suite} {Sid W Ref : Type} [Fintype Sid] [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK)

    [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def adversarial : Run S Sid := fun w T _ r =>
  Honest.observe (E.kernel (plainReal sid {0} S) W Ref) Y (({r,s := w.2.2.2},fresh sid w.1 T),ρ)

def publicScript (w : Side S Sid) (T : S.Book) (k : S.KeysMsg) : Honest.Script S :=
  let s := w.2.2.2
  let R := replyAt T s k
  let x := eff R.2.1 (fun _ => R.2.2) (fun p => w.2.1 p.1 p.2)
  let u := fun σ : Bits S.n =>
    (w.2.2.1,fun j => σ j + S.π (mix (S.B w.2.2.1 j) x))
  ⟨k,R.1,u,fun σ M => payloadAt T s R.2 M (u σ)⟩

def publicRun (fake : Bool) : Passive S Sid := fun w T k =>
  let F := publicScript w T k
  let F' := if fake then Honest.hidden F else F
  Honest.observe (E.kernel (Honest.delivery F') W Ref) Y ((.start none none,fresh sid w.1 T),ρ)

def pass (fake : Bool) := if fake then Honest.zeroTranscript E sid Y ρ else Honest.transcript E sid Y ρ

theorem passive_actual (fake : Bool) :
    (Honest.tapes E enc key).bind (pass E sid Y ρ fake) =
      actual enc key (visible (publicRun E sid Y ρ fake)) := by
  rw [tapes_eq E sid enc key]
  unfold actual
  refine congrArg _ (funext fun w => ?_)
  unfold Switch.original
  refine congrArg _ (funext fun y => congrArg _ (funext fun T =>
    congrArg _ (funext fun z => congrArg _ (funext fun l => ?_))))
  cases fake <;> simp only [pass,Bool.false_eq_true,↓reduceIte,Honest.zeroTranscript,
    Honest.transcript,local_fresh] <;> rfl

variable [Fintype S.SK] {AQ AR : Type} {LA : ℕ → AQ → Type}

theorem passive_switch (fake : Bool) :
    |((Honest.tapes E enc key).bind (pass E sid Y ρ fake) true).toReal -
     (unkeyed enc (publicRun E sid Y ρ fake) true).toReal| =
      passiveFee enc key (publicRun E sid Y ρ fake) := by
  rw [passive_actual]
  exact honest_change ..

theorem sender_switch (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A {0} Z
    let run := adversarial E sid (J k z) (J.init k z)
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {0} Z k z true).toReal -
      (expanded enc key run true).toReal| ≤ senderFee enc key run := by
  dsimp only
  rw [real_exec]
  unfold backend
  rw [QMachine.comp_init_eval]
  let J := joint A {0} Z
  let f := fun w : Honest.Draw S Sid =>
    Honest.observe (E.kernel (plainReal sid {0} S) _ _) (J k z) (w,J.init k z)
  change |((Honest.tapes E enc key).bind f true).toReal - _| ≤ _
  rw [tapes_eq E sid enc key]
  exact sender_change enc key (adversarial E sid (J k z) (J.init k z))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame
