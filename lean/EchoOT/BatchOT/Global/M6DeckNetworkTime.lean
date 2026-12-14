import EchoOT.BatchOT.Global.M6DeckNetworkDraw
import EchoOT.BatchOT.Global.M6FixedCodecWarmPPT

/-! # Preserving the prepared state across a scheduling request -/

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
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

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

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem passiveScheduleDraw_ppt (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : X → ℕ) (st msg : X → Word)
    (hp : IsPPTOn enc encBits (fun x =>
      postDrawCode I c (k x) <$> passiveDraw I sid c d port sidCode coords (k x) (st x)))
    (hs : IsPPTOn (encSigma enc (fun x => postDrawCode I c (k x))) (encProd encBits encBits)
      (fun y =>
        let j := k y.1
        let tab := passiveTables sid sidCode coords j (st y.1) sid
        let q := readWord (schedule (F j) (D j)) (.read 0) ((msg y.1).drop 1)
        (fun ((a,v),z) => (word (realReply (F j) (D j)) a, word (c j) (z,some v))) <$>
          (scheduleHonest (I.hide j) tab (parseHeader port j (st y.1)).2 q y.2.1).run y.2.2)) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      passiveScheduleDraw I D sid c d port sidCode coords (k x) (st x) (msg x)) := by
  have h := bindDraw (code := fun x => postDrawCode I c (k x))
    (draw := fun x => passiveDraw I sid c d port sidCode coords (k x) (st x))
    (out := encProd encBits encBits) _ hp hs
  refine h.congr fun x => ?_
  simp only [passiveScheduleDraw,bind_pure_comp]

theorem passiveStep_network (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : X → PPTParam 0)
    (u : PublicWords sidCode coords sid)
    {T : ∀ k, M6HonestQPTState.TapeFields (F k)} (t : FieldWidths F D T)
    (hk : ComputableInPolyTime (fun x => (r x).secParam) enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (hy : ComputableInPolyTime (fun x => word (c (r x).secParam)
        (passiveLocal I c d (r x).secParam (st x))) enc encBits)
    (h : IsPPTOn enc (encProd encBits encBits) (fun x =>
      passiveScheduleDraw I D sid c d port sidCode coords (r x).secParam (st x) (msg x))) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      passiveStep I D sid c d port circuit p (r x) (.inl (.inr ())) (st x) (msg x)) :=
  (routedDraw_ppt I D sid c d port u t hk ht hm hy h).isOraclePPTOn.of_eq
    fun x => (passiveSchedule_eq I D sid c d port circuit p (r x) (st x) (msg x)).symm

end EchoOT.BatchOT.Global.M6Profile
