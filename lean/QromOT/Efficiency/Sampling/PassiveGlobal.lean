import QromOT.Efficiency.Sampling.PassiveSeed
import QromOT.Efficiency.Sampling.Reader

/-! # Building the passive test's two overlays from encoded state -/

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

theorem passiveDescriptor_fields (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (a : ChallengeCode matrix port)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (data : ∀ x, Writes (F (k x))) (v : ∀ x, PassiveReads.Small (F (k x)))
    (hd : ComputableInPolyTime (fun x => word (honestWrites (F (k x)) (matrix (k x)))
      (data x)) enc encBits)
    (hv : ComputableInPolyTime (fun x => word (prefixPatch (F (k x))) (v x).hashes)
      enc encBits) :
    ComputableInPolyTime (fun x => honestInput (S := fun _ => Sid) (b := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid) (k x) (bankInput (st x)) (data x) (v x)
      (history (F (k x)) Sid (st x))) enc (doubleEncoding encUnary) := by
  obtain ⟨hf,hr⟩ := passive_rows (data := data) sid w t a hk hd
  have hs := seedWord_ppt (p := fun x => (v x).hashes) sid t hk (u.addr.comp hk) (u.ans.comp hk) hv
  let d := fun x => honestPatch sid (initialAnswer sidCode coords sid (k x) (st x)) (data x) (v x)
  apply u.inputs hk ht d
  simp only [d,honestPatch,cache_append]
  exact bitsAppend (u.patch hk ht _ hs) (bitsAppend (u.patch hk ht _ hf) (u.patch hk ht _ hr))

omit [∀ k, Nonempty (F k).Row] in
theorem baseReader_ppt (u : PublicWords sidCode coords sid)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun x : X × List Bool =>
      List.ofFn (initialAnswer sidCode coords sid (k x.1) (st x.1)
        (BitString.ofList (A (F (k x.1)) Sid) x.2))) (encProd enc encBits) encBits := by
  have input := (SimQPT.answerPrefix_ppt (u.addr.comp hk))
  have h := (bankWords_ppt (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) u.route u.encode).comp
    (((hk.prod (bankInput_ppt.comp ht)).comp (fst enc encBits)).prod input)
  have h' := (SimQPT.answerPrefix_ppt (u.ans.comp hk)).comp ((fst enc encBits).prod h)
  refine h'.of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,paddedList]
  rfl

end QromOT.BatchOT.Global.CertifiedProfile
