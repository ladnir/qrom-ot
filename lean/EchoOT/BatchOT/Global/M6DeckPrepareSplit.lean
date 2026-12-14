import EchoOT.BatchOT.Global.M6DeckFinishPrefix
import EchoOT.BatchOT.Global.M6DeckPassiveLink
import EchoOT.BatchOT.Global.M6DeckBaseReader

/-! # Testing the cache tag and decoding the private state -/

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

open ComputableInPolyTime M6Prefix
open Cslib.Encoding (undelimit dropDelimited)
variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
    {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {st msg : X → List Bool}

open Cslib.Probability FullParallel M6Gate M6SetupWords

open M6FixedCodec M6HonestQPTFrame M6Rows
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, M6HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]

open M6HonestQPTField (Algebra Crypto)
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTSender (OddWord)
open M6HonestQPTReadWord (ReadFields)
open M6Private

variable {hide : ∀ j, Receiver.Rows.RowHiding (F j)}
    {tail : ∀ j, BitCode (hide j).Tail}

variable (deflt : ∀ k, HonestPublicState (I.hide k)) {tl : ∀ j, BitCode (I.hide j).Tail}

omit [∀ k, Nonempty (F k).Row] in
theorem passiveLocal_ppt (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tl) (hm : UniformCode matrix)
    (hd : ComputableInPolyTime (fun j => word
      (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (deflt j)) encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime st enc encBits) :
    let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
    ComputableInPolyTime (fun x => word (c (k x)) (passiveLocal I c deflt (k x) (st x))) enc encBits :=
  (normalize_ppt _ deflt (uniform_honestPrefix t v htail hm).valid hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp hs)))

omit [∀ k, Nonempty (F k).Row] in
theorem passiveSplit (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hm : UniformCode matrix)
    (hk : ComputableInPolyTime k enc encUnary)
    (z : ∀ x, HonestPublicState (hide (k x)))
    (hw : ComputableInPolyTime (fun x => word
      (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) (z x)) enc encBits) :
    ComputableInPolyTime (fun x => word
      (honestInner (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) (z x).1) enc encBits ∧
    ComputableInPolyTime (fun x => (z x).2.isSome) enc encBool := by
  let inner := fun j => honestInner (F j) (T j) (D j) (tail j) (matrix j)
  let front := fun j => passiveFront (F j) (D j)
  let c := fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)
  have hh : HasWidth inner := by
    have hc : HasWidth c := (uniform_honestPrefix t v htail hm).width
    have hf : HasWidth front := (uniform_passiveFront t v).width
    refine (unary_sub' hc hf).of_enc_eq ?_
    intro j
    change _ = encUnary (((inner j).width + (front j).width) - (front j).width)
    rw [Nat.add_sub_cancel]
  have hr := projectRight (v := z) (c := fun y => inner (k y))
    (d := fun y => front (k y)) (hh.comp hk) hw
  refine ⟨projectLeft (v := z) (c := fun y => inner (k y))
    (d := fun y => front (k y)) (hh.comp hk) hw, ?_⟩
  refine ((headD false (encA := encBool)).comp hr).of_enc_eq ?_
  intro x
  exact congrArg encBool (isSomeWord _ _).symm

end EchoOT.BatchOT.Global.M6Profile
