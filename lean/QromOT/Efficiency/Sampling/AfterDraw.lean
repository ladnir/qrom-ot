import QromOT.Efficiency.Sampling.Flags
import QromOT.Efficiency.Reduction.Codec.WarmPartyStep

/-! # Actual delivery, poll and injection handlers for the passive test -/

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

open HonestQPTField (Algebra Crypto)
open HonestQPTTags (CheckIndex)
open HonestQPTFirst (LocalWidths)
open HonestQPTSender (OddWord)
open HonestQPTReadWord (ReadFields)
open CertifiedPrivate

variable {hide : ∀ j, Receiver.Rows.RowHiding (F j)}
    {tail : ∀ j, BitCode (hide j).Tail}

variable [∀ j, Nonempty (F j).Table]
  (deflt : ∀ k, HonestPublicState (I.hide k)) {tl : ∀ j, BitCode (I.hide j).Tail}

open CertifiedFixedCodec.PassiveSchedule
open CertifiedNetworkCodecs (schedule realReply)

theorem afterDraw_fields (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htl : UniformCode tl) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tl j)))
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits)
    (hreq : ComputableInPolyTime msg enc encBits)
    (msgFull : ∀ j, Function.Surjective (D j).message.enc)
    (z : ∀ x, PassiveReads.Small (F (k x)) × Compact.PassiveReduction.State (I.hide (k x)))
    (hz : ComputableInPolyTime (fun x => word (honestPrefix (F (k x)) (T (k x)) (D (k x))
      (tl (k x)) (matrix (k x))) ((z x).2,some (z x).1)) enc encBits) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      let j := k x
      let tab := passiveTables sid sidCode coords j (st x) sid
      let q := readWord (schedule (F j) (D j)) (.read 0) ((msg x).drop 1)
      (fun ((a,v'),s) => (word (realReply (F j) (D j)) a,
        word (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (s,some v'))) <$>
        (scheduleHonest (I.hide j) tab (parseHeader port j (st x)).2 q (z x).1).run (z x).2) := by
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x) sid
  let ch := fun x => (parseHeader port (k x) (st x)).2
  let q := fun x => readWord (schedule (F (k x)) (D (k x))) (.read 0) ((msg x).drop 1)
  have hq := (schedule_normalize t v).comp (hk.prod (bitsDropWithInput hreq (const 1)))
  have ⟨hread,hdel,hwho⟩ := schedule_flags_ppt (k := k) D q hq
  have h0 := (passiveSplit D t v htl hm hk (fun x => ((z x).2,some (z x).1)) hz).1
  have hr := readyValue_ppt D sid u w t v htl hm a R A B O idx wa nw cold hk hs (fun x => (z x).2) h0
  refine scheduleHonest_ppt t v htl hm tab ch q z hk hread hdel hwho hz hr ?_
  simp only [CertifiedPartyUniform.word_prod] at hr
  have hy := (splitAppend (by simp only [length_word]; exact (uniform_honestWrites t v hm).width.comp hk) hr).2
  exact warmNet_ppt A t _ _ hk hy hwho (warmPairSampler_ppt t msgFull) (warmChoiceSampler_ppt t)

end QromOT.BatchOT.Global.CertifiedProfile
