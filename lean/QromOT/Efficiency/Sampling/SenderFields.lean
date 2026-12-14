import QromOT.Efficiency.Reduction.Codec.SenderNetworkFixed
import QromOT.Efficiency.Reduction.Codec.Profile

/-! # The sender reduction controller from individual efficient operations

The table algorithm is calculated on the raw state and the normalized LWE
word, including the history of writes. There is no evaluation oracle in the
hypotheses of this construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid)

open CertifiedFixed FS AuthReceiverReplay CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
    {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {st msg : X → List Bool}

open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords

open CertifiedFixedCodec HonestQPTFrame CertifiedRows
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]

open HonestQPTField (Algebra Crypto)
open HonestQPTTags (CheckIndex)
open HonestQPTFirst (LocalWidths)
open scoped ENNReal NNReal

theorem senderBody_fields
    (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (g : Crypto F D T)
    (alg : Algebra F D) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (p : Polynomial ℕ) :
    senderBody I D sid (senderCode D T) d port circuit p := by
  apply senderBody_dispatch I D sid d u w t v a g hd p
  let eval := fun x : ℕ × List Bool => tableReader sid sidCode coords
    (senderDescriptor sid (senderCode D T) d port sidCode coords x.1 x.2)
  refine senderStep_network_fixed I D T sid d u port circuit p t v alg g idx wa nw hd eval ?_ ?_
  · have h := senderDescriptor_fields D sid d u w t v a g hd
      (fst encUnary encBits) (snd encUnary encBits)
    exact tableReader_ppt sid u h
  · exact senderReader_eq sid (senderCode D T) d port sidCode coords

theorem senderController_fields
    (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (g : Crypto F D T)
    (alg : Algebra F D) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (fields : SenderFields (T := T) (D := D) I.key)
    (err : ℕ → NNReal) (negl : Negligible err)
    (bound : ∀ k, (senderCoinsDraw t fields).error k ≤ (err k : ENNReal))
    (p : Polynomial ℕ) :
    Nonempty (senderController I D sid port circuit p) :=
  sender_of_body I D sid (senderCode D T) d (senderFromFields I t fields err negl bound)
    a.norm u.addr u.ans (uniform_senderPrefix t v).valid hd p
    (senderBody_fields I D sid d u w t v a g alg idx wa nw hd p)

end QromOT.BatchOT.Global.CertifiedProfile
