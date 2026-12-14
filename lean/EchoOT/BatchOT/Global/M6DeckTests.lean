import EchoOT.BatchOT.Global.M6DeckPassiveFields
import EchoOT.BatchOT.Global.M6DeckSenderTest

/-! # Both reduction tests with a single read-only LWE challenge

The sampler is charged at initialization. Public queries Q, submitted
entries W and internal activations N determine separate degree bounds.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (M6SetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))

open M6Fixed
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

open M6Rows M6HonestQPTFrame M6FixedCodec M6PartyUniform
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, M6HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]
open M6HonestQPTField (Algebra Crypto)
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFirst (LocalWidths)
open scoped ENNReal NNReal

/-- Scalar operations, representations and one-time sampling budgets shared
by the two tests. In particular there is no hypothesis on a whole activation,
on the number of queries by a caller, or on indistinguishability. -/
structure ReductionFields (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k)) where
  tapes : ∀ k, M6HonestQPTState.TapeFields (F k)
  mat : ∀ k, BitCode (F k).RowPub
  tail : ∀ k, BitCode (I.hide k).Tail
  dims : Widths F sidCode coords
  publicWords : PublicWords sidCode coords sid
  writes : WriteFields F D
  sizes : FieldWidths F D tapes
  images : FieldValidity F D tapes
  matrixCode : UniformCode mat
  tailCode : UniformCode tail
  challenge : ChallengeCode mat port
  read : M6HonestQPTReadWord.ReadFields F sid
  alg : Algebra F D
  crypt : Crypto F D tapes
  odd : M6HonestQPTSender.OddWord F tapes
  index : CheckIndex F D
  localWidths : LocalWidths F
  messageFull : ∀ k, Function.Surjective (D k).message.enc
  cold : DefaultWord (fun k => honestCoins (F k) (tapes k) (D k) (tail k))
  key : DefaultWord (fun k => (F k).keyCode)
  pad : DefaultWord (fun k => (F k).padCode)
  keygen : DefaultWord (fun k => (tapes k).keygen)
  seed : DefaultWord (fun k => (F k).seedCode)
  outSeed : DefaultWord (fun k => (D k).outSeed)
  sender : SenderFields (T := tapes) (D := D) I.key
  passive : HonestFields (T := tapes) (D := D) (tail := tail) I.enc I.key
  err : ℕ → NNReal
  small : Negligible err
  senderError : ∀ k, (senderCoinsDraw sizes sender).error k ≤ (err k : ENNReal)
  passiveError : ∀ k, (honestCoinsDraw sizes passive).error k ≤ (err k : ENNReal)

omit [∀ k, Nonempty (F k).RowPub] in
theorem reduction_controllers
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (r : ReductionFields I D sid port sidCode coords) :
    (∀ p, Nonempty (senderController I D sid port circuit p)) ∧
    (∀ p, Nonempty (passiveController I D sid port circuit p)) := by
  let d := senderDefault r.sizes r.key r.pad r.keygen r.seed r.outSeed
  let b := honestDefault r.cold r.sizes r.images r.tailCode r.matrixCode
  exact ⟨senderController_fields I D sid d.val r.publicWords r.writes r.sizes r.images
      r.challenge r.crypt r.alg r.index r.localWidths r.read.nativeWidth d.ppt
      r.sender r.err r.small r.senderError,
    passiveController_fields I D sid b.val r.publicWords r.writes r.sizes r.images
      r.tailCode r.matrixCode r.challenge r.read r.alg r.crypt r.odd r.index r.localWidths
      r.read.nativeWidth r.cold b.ppt r.messageFull r.passive r.err r.small r.passiveError⟩

theorem tests_of_fields
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (r : ReductionFields I D sid port sidCode coords)
    (hw : M6NetworkWidths.PrimitiveBounds F D) :
    Tests I D sid (LA := LA) external A coords sidCode port := by
  obtain ⟨hs,hp⟩ := reduction_controllers I D sid circuit r
  exact tests_of_controllers I D sid (LA := LA) external A r.dims hw r.challenge.norm hs hp

end EchoOT.BatchOT.Global.M6Profile
