import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.DrawFields
import QromOT.Efficiency.Reduction.Codec.PassiveSchedulePPT

/-! # The command and party fields of normalized network requests -/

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

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

open CertifiedNetworkCodecs (realReply schedule Fields partyReply partyReply_width)
open CertifiedFixedCodec HonestQPTFrame CertifiedRows

open CertifiedFixedCodec.PassiveSchedule
open CertifiedNetworkCodecs (partyIndex)
open private scheduleWords from QromOT.Efficiency.Reduction.Codec.ScheduleDispatch

private theorem flags {P : Params} (D : Fields P) (q : ReceiverRuntime.Schedule P) :
    let m := word (schedule P D) q
    (decide (m.take 2 = [false,true]),decide (m.take 2 = [false,false]),
      decide (slice m 2 1 = [false])) = (isRead q, isDeliver q, decide (party q = 0)) := by
  obtain ⟨pad,h⟩ := scheduleWords D q
  cases q with
  | read i | deliver i | inject i m =>
    fin_cases i <;> simp only [h] <;> rfl

theorem schedule_flags_ppt (q : ∀ x, ReceiverRuntime.Schedule (F (k x)))
    (h : ComputableInPolyTime (fun x => word (schedule (F (k x)) (D (k x))) (q x)) enc encBits) :
    ComputableInPolyTime (fun x => isRead (q x)) enc encBool ∧
    ComputableInPolyTime (fun x => isDeliver (q x)) enc encBool ∧
    ComputableInPolyTime (fun x => decide (party (q x) = 0)) enc encBool := by
  have tag := bitsTakeWithInput h (const 2)
  have hp := slice_lift h (const 2) (const 1)
  refine ⟨(decide_eq' tag (const [false,true])).of_enc_eq ?_,
    (decide_eq' tag (const [false,false])).of_enc_eq ?_,
    (decide_eq' hp (const [false])).of_enc_eq ?_⟩
  · exact fun x => congrArg encBool (congrArg Prod.fst (flags (D (k x)) (q x))).symm
  · exact fun x => congrArg encBool (congrArg (fun r => r.2.1) (flags (D (k x)) (q x))).symm
  · exact fun x => congrArg encBool (congrArg (fun r => r.2.2) (flags (D (k x)) (q x))).symm

end QromOT.BatchOT.Global.CertifiedProfile
