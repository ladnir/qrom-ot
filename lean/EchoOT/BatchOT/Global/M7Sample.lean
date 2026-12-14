import EchoOT.BatchOT.Global.M7SampleCore
import EchoOT.BatchOT.Global.M7Field
import EchoOT.BatchOT.Global.M7RateInstances

/-! Exact initialization for the concrete growing Regev family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EchoOT.BatchOT.Global.M7Sample

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq
open FS.Growing38
open M6FixedCodec M6PartyUniform
open M6PassiveQPTInit (ScalarAccuracy)
open scoped NNReal ENNReal

abbrev F := M7Rate.F
abbrev I := M7Rate.instances
abbrev D := M7Field.D Regev.scheme
abbrev T := M7Field.T Regev.scheme

local instance keyCoinsNonempty : ∀ k, Nonempty (F k).KeyCoins := fun k => ⟨(0 : FS.Growing38.Bits (kcSize k))⟩
local instance encCoinsNonempty : ∀ k, Nonempty (F k).EncCoins := fun k => ⟨(0 : FS.Growing38.Bits (ecSize k))⟩

abbrev tail (k : ℕ) : BitCode (I.hide k).Tail := bitsCode (vSize k)

theorem tailWidth : HasWidth tail := bits_width_ppt vSize_ppt

theorem tailFull (k : ℕ) : Function.Surjective (tail k).enc := M7Field.bits_full _

private theorem full : FullFields D T tail where
  key _ := M7Field.bits_full _
  pad _ := M7Field.bits_full _
  seed _ := M7Field.bits_full _
  outSeed := M7Field.outSeedFull _
  keygen _ := M7Field.bits_full _
  label _ := M7Field.bits_full _
  odd := M7Field.oddFull _
  salt _ := M7Field.bits_full _
  offset _ := M7Field.bits_full _
  outSalt _ := M7Field.bits_full _
  enc _ := M7Field.bits_full _
  message := M7Field.messageFull _
  tailDraw := tailFull

private theorem keyLaw (k : ℕ) :
    Cslib.Probability.PMF.uniformOfFintype (F k).KeyCoins = (I.key k).eval :=
  (ProbComp.eval_uniform _).symm

private theorem encLaw (k : ℕ) :
    Cslib.Probability.PMF.uniformOfFintype (F k).EncCoins = (I.enc k).eval :=
  (ProbComp.eval_uniform _).symm

def passive : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key :=
  exactFields (M7Field.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw

abbrev sender := passive.toSenderFields

def scalarAccuracy : ScalarAccuracy passive :=
  accuracy (M7Field.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw

theorem senderError (k : ℕ) :
    (senderCoinsDraw (M7Field.fieldWidths Regev.scheme) sender).error k ≤ (0 : NNReal) :=
  sender_error (M7Field.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw k

theorem passiveError (k : ℕ) :
    (honestCoinsDraw (M7Field.fieldWidths Regev.scheme) passive).error k ≤ (0 : NNReal) :=
  passive_error (M7Field.fieldWidths Regev.scheme) tailWidth full keyLaw encLaw k

end EchoOT.BatchOT.Global.M7Sample
