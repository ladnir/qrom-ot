
import QromOT.Efficiency.Reduction.Codec.Tapes
import QromOT.Efficiency.Passive.InitAccuracy

/-! Exact finite-word samplers and their initializer error ledger. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevSample

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq
open CertifiedFixedCodec CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields)
open PassiveQPTInit (ScalarAccuracy)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal NNReal

variable {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  {encS : ∀ k, ProbComp (F k).EncCoins} {keyS : ∀ k, ProbComp (F k).KeyCoins}

structure FullFields (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (T : ∀ k, TapeFields (F k))
    (tail : ∀ k, BitCode (H k).Tail) : Prop where
  key : ∀ k, Function.Surjective (F k).keyCode.enc
  pad : ∀ k, Function.Surjective (F k).padCode.enc
  seed : ∀ k, Function.Surjective (F k).seedCode.enc
  outSeed : ∀ k, Function.Surjective (D k).outSeed.enc
  keygen : ∀ k, Function.Surjective (T k).keygen.enc
  label : ∀ k, Function.Surjective (F k).labCode.enc
  odd : ∀ k, Function.Surjective (T k).odd.enc
  salt : ∀ k, Function.Surjective (F k).saltCode.enc
  offset : ∀ k, Function.Surjective (F k).offsetCode.enc
  outSalt : ∀ k, Function.Surjective (F k).outSaltCode.enc
  enc : ∀ k, Function.Surjective (T k).encryption.enc
  message : ∀ k, Function.Surjective (D k).message.enc
  tailDraw : ∀ k, Function.Surjective (tail k).enc

variable [∀ k, Nonempty (F k).KeyCoins] [∀ k, Nonempty (F k).EncCoins]

def exactFields (w : FieldWidths F D T) (tw : HasWidth tail) (h : FullFields D T tail)
    (hk : ∀ k, uniformOfFintype (F k).KeyCoins = (keyS k).eval)
    (he : ∀ k, uniformOfFintype (F k).EncCoins = (encS k).eval) :
    HonestFields (T := T) (D := D) (tail := tail) encS keyS where
  key := EncodedSampler.full w.key h.key
  pad := EncodedSampler.full w.pad h.pad
  seed := EncodedSampler.full w.seed h.seed
  outSeed := EncodedSampler.full w.outSeed h.outSeed
  keygen := (EncodedSampler.full w.keygen h.keygen).withLaw hk
  label := EncodedSampler.full w.label h.label
  odd := EncodedSampler.full w.odd h.odd
  salt := EncodedSampler.full w.salt h.salt
  offset := EncodedSampler.full w.offset h.offset
  outSalt := EncodedSampler.full w.outSalt h.outSalt
  enc := (EncodedSampler.full w.encryption h.enc).withLaw he
  message := EncodedSampler.full w.message h.message
  tailDraw := EncodedSampler.full tw h.tailDraw

variable (w : FieldWidths F D T) (tw : HasWidth tail) (h : FullFields D T tail)
    (hk : ∀ k, uniformOfFintype (F k).KeyCoins = (keyS k).eval)
    (he : ∀ k, uniformOfFintype (F k).EncCoins = (encS k).eval)

def accuracy : ScalarAccuracy (exactFields w tw h hk he) where
  bound := fun _ => 0
  negligible := negligible_zero
  key := fun _ => le_rfl
  pad := fun _ => le_rfl
  seed := fun _ => le_rfl
  outSeed := fun _ => le_rfl
  keygen := fun _ => le_rfl
  label := fun _ => le_rfl
  odd := fun _ => le_rfl
  salt := fun _ => le_rfl
  offset := fun _ => le_rfl
  outSalt := fun _ => le_rfl
  enc := fun _ => le_rfl
  message := fun _ => le_rfl
  tail := fun _ => le_rfl

set_option maxHeartbeats 3000000 in
theorem sender_error (k : ℕ) : (senderCoinsDraw w (exactFields w tw h hk he).toSenderFields).error k ≤ (0 : NNReal) := by
  simp [senderCoinsDraw, nonceSampler, EncodedSampler.uniformBoth, EncodedSampler.uniformRows,
    EncodedSampler.uniformTransfer, EncodedSampler.uniformVector, EncodedSampler.uniformProd,
    EncodedSampler.rowSample, EncodedSampler.bit, EncodedSampler.transfer, EncodedSampler.prod,
    EncodedSampler.replicate, EncodedSampler.withLaw, EncodedSampler.full, exactFields]

set_option maxHeartbeats 3000000 in
theorem passive_error (k : ℕ) : (honestCoinsDraw w (exactFields w tw h hk he)).error k ≤ (0 : NNReal) := by
  simp [honestCoinsDraw, sendCoinsDraw, nonceSampler, EncodedSampler.uniformBoth,
    EncodedSampler.uniformRows, EncodedSampler.uniformChecks, EncodedSampler.uniformTransfer,
    EncodedSampler.uniformVector, EncodedSampler.uniformProd, EncodedSampler.rowSample,
    EncodedSampler.bit, EncodedSampler.transfer, EncodedSampler.prod, EncodedSampler.replicate,
    EncodedSampler.withLaw, EncodedSampler.full, exactFields]

end QromOT.BatchOT.Global.RegevSample
