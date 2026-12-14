import QromOT.Regev.Sampling.Core
import QromOT.Regev.Encoding.Basic
import QromOT.Regev.Bounds.Instances

/-! Exact initialization for the concrete growing Regev family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace QromOT.BatchOT.Global.RegevSample

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq
open FS.Growing
open CertifiedFixedCodec CertifiedPartyUniform
open PassiveQPTInit (ScalarAccuracy)
open scoped NNReal ENNReal

abbrev F := RegevRate.F
abbrev I := RegevRate.instances
abbrev D := RegevField.D Regev.scheme
abbrev T := RegevField.T Regev.scheme

local instance keyCoinsNonempty : ∀ k, Nonempty (F k).KeyCoins := fun k => ⟨(0 : FS.Growing.Bits (kcSize k))⟩
local instance encCoinsNonempty : ∀ k, Nonempty (F k).EncCoins := fun k => ⟨(0 : FS.Growing.Bits (ecSize k))⟩

abbrev tail (k : ℕ) : BitCode (I.hide k).Tail := bitsCode (vSize k)

theorem tailWidth : HasWidth tail := bits_width_ppt vSize_ppt

theorem tailFull (k : ℕ) : Function.Surjective (tail k).enc := RegevField.bits_full _

private theorem full : FullFields D T tail where
  key _ := RegevField.bits_full _
  pad _ := RegevField.bits_full _
  seed _ := RegevField.bits_full _
  outSeed := RegevField.outSeedFull _
  keygen _ := RegevField.bits_full _
  label _ := RegevField.bits_full _
  odd := RegevField.oddFull _
  salt _ := RegevField.bits_full _
  offset _ := RegevField.bits_full _
  outSalt _ := RegevField.bits_full _
  enc _ := RegevField.bits_full _
  message := RegevField.messageFull _
  tailDraw := tailFull

private theorem keyLaw (k : ℕ) :
    Cslib.Probability.PMF.uniformOfFintype (F k).KeyCoins = (I.key k).eval :=
  (ProbComp.eval_uniform _).symm

private theorem encLaw (k : ℕ) :
    Cslib.Probability.PMF.uniformOfFintype (F k).EncCoins = (I.enc k).eval :=
  (ProbComp.eval_uniform _).symm

def passive : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key :=
  exactFields (RegevField.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw

abbrev sender := passive.toSenderFields

def scalarAccuracy : ScalarAccuracy passive :=
  accuracy (RegevField.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw

theorem senderError (k : ℕ) :
    (senderCoinsDraw (RegevField.fieldWidths Regev.scheme) sender).error k ≤ (0 : NNReal) :=
  sender_error (RegevField.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw k

theorem passiveError (k : ℕ) :
    (honestCoinsDraw (RegevField.fieldWidths Regev.scheme) passive).error k ≤ (0 : NNReal) :=
  passive_error (RegevField.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw k

end QromOT.BatchOT.Global.RegevSample
