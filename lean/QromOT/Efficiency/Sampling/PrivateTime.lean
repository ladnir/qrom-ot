import QromOT.Efficiency.Sampling.PrivateReader
import QromOT.Efficiency.Reduction.Codec.Defaults

/-! # Uniform private reader for the initial passive key view -/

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

theorem privateReader_ppt (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (a : ChallengeCode matrix port)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (data : ∀ x, Writes (F (k x)))
    (hd : ComputableInPolyTime (fun x => word (honestWrites (F (k x)) (matrix (k x)))
      (data x)) enc encBits) :
    ComputableInPolyTime (fun y : X × List Bool =>
      tableReader sid sidCode coords (privateInput sid sidCode coords (k y.1)
        (st y.1) (data y.1)) y.2) (encProd enc encBits) encBits := by
  apply tableReader_ppt sid u (p := fun x => privateInput sid sidCode coords (k x) (st x) (data x))
  have hdg : HasWidth (fun j => SimQPT.digestCode (F j)) := t.digest
  have hb := (DefaultWord.none (width_prod (width_prod hdg hdg) t.seed)).ppt.comp hk
  exact passiveDescriptor_fields D sid u w t a hk ht data (fun x => blankFront (F (k x))) hd hb

end QromOT.BatchOT.Global.CertifiedProfile
