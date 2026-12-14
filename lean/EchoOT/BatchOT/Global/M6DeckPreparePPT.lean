import EchoOT.BatchOT.Global.M6DeckPrepareEmpty
import EchoOT.BatchOT.Global.M6DeckPrepareCache

/-! # Computing the post-draw code from the raw header and cache -/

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

variable [∀ j, Nonempty (F j).Table]
  (deflt : ∀ k, HonestPublicState (I.hide k)) {tl : ∀ j, BitCode (I.hide j).Tail}

theorem passiveDraw_ppt (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htl : UniformCode tl) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tl j)))
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits)
    (hd : ComputableInPolyTime (fun j => word
      (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (deflt j)) encUnary encBits)
    (hw : ∀ y : ∀ x, Warm (F (k x)),
      ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (y x)) enc encBits →
      IsPPTOn enc encBits (fun x => word (honestWarm (F (k x)) (D (k x))) <$>
        (Prod.snd <$> warmNet (.deliver 1) (y x)))) :
    IsPPTOn enc encBits (fun x =>
      let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
      postDrawCode I c (k x) <$> passiveDraw I sid c deflt port sidCode coords (k x) (st x)) := by
  let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
  let z := fun x => passiveLocal I c deflt (k x) (st x)
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x) sid
  let ch := fun x => (parseHeader port (k x) (st x)).2
  have hp := passiveLocal_ppt I D deflt t v htl hm hd hk hs
  have ⟨h0,hb⟩ := passiveSplit D t v htl hm hk z hp
  have pr := readyValue_ppt D sid u w t v htl hm a R A B O idx wa nw cold hk hs (fun x => (z x).1) h0
  have he := prepare_word D sid u t v htl hm hk hs ch (fun x => (z x).1) pr hw
  exact prepare_cached (hide := I.hide) (k := k) c tab ch z hb hp he

end EchoOT.BatchOT.Global.M6Profile
