import QromOT.Efficiency.Sampling.SenderEval
import QromOT.Efficiency.Sampling.First
import QromOT.Efficiency.Reduction.Codec.Uniform

/-! # Building the sender test's oracle circuit input from its live state -/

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

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed] in
theorem senderDescriptor_fields
    (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (g : HonestQPTField.Crypto F D T)
    (hd : ComputableInPolyTime (fun k => word (senderPrefix (F k) (T k) (D k)) (d k))
      encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun x =>
      senderDescriptor sid (fun j => senderPrefix (F j) (T j) (D j)) d port sidCode coords
        (k x) (st x)) enc (doubleEncoding encUnary) := by
  let code := fun j => senderPrefix (F j) (T j) (D j)
  have localWord := (normalize_ppt code d (uniform_senderPrefix t v).valid hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp ht)))
  have coins := projectLeft (v := fun x => senderLocal code d (k x) (st x))
    (c := fun x => senderCoins (F (k x)) (T (k x)) (D (k x)))
    (d := fun x => senderMemory (F (k x)) (T (k x)) (D (k x)))
    ((uniform_senderCoins t v).width.comp hk) localWord
  let ch := fun x => (parseHeader port (k x) (st x)).2
  have h := a.parsed hk ht
  exact senderDescriptor_ppt sid code d u port hk ht
    (first_ppt (ch := ch) (d := fun x => (senderLocal code d (k x) (st x)).1)
      sid w t a g hk h coins) (setup_ppt (ch := ch) sid w t a hk h)

end QromOT.BatchOT.Global.CertifiedProfile
