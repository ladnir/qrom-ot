import EchoOT.BatchOT.Global.M6DeckDrawFields
import EchoOT.BatchOT.Global.M6FixedCodecPassiveSchedulePPT

/-! # The command and party fields of normalized network requests -/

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
variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid)

open M6Fixed FS AuthReceiverReplay M6PartyUniform
open EchoOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime M6Prefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel M6Gate M6SetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

open M6NetworkCodecs (realReply schedule Fields partyReply partyReply_width)
open M6FixedCodec M6HonestQPTFrame M6Rows

open M6FixedCodec.PassiveSchedule
open M6NetworkCodecs (partyIndex)
open private scheduleWords from EchoOT.BatchOT.Global.M6FixedCodecScheduleDispatch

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

end EchoOT.BatchOT.Global.M6Profile
