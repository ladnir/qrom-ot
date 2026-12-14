import QromOT.Efficiency.Sampling.ScheduleFields
import QromOT.Efficiency.Reduction.Codec.Profile

/-! # The passive controller from scalar operations and tape samplers -/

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

variable [∀ j, Nonempty (F j).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (deflt : ∀ k, HonestPublicState (I.hide k)) {tl : ∀ j, BitCode (I.hide j).Tail}

open CertifiedFixedCodec.PassiveSchedule
open CertifiedNetworkCodecs (schedule realReply)
theorem passiveBody_fields (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htl : UniformCode tl) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tl j)))
    (hd : ComputableInPolyTime (fun j => word
      (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (deflt j)) encUnary encBits)
    (msgFull : ∀ j, Function.Surjective (D j).message.enc)
    (p : Polynomial ℕ) :
    passiveBody I D sid (fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j))
      deflt port circuit p := by
  let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
  let k := fun x : TestInput => x.1.secParam
  let st := fun x : TestInput => x.2.2
  let req := fun x : TestInput => x.2.1.2
  have hk : ComputableInPolyTime k testEnc encUnary := by unfold k testEnc encHandlerCall; fun_prop
  have hs : ComputableInPolyTime st testEnc encBits := by unfold st testEnc encHandlerCall; fun_prop
  have hr : ComputableInPolyTime req testEnc encBits := by unfold req testEnc encHandlerCall; fun_prop
  have hp := passiveLocal_ppt I D deflt t v htl hm hd hk hs
  refine passiveBody_dispatch I D sid c deflt port circuit p u (uniform_honestPrefix t v htl hm).valid hd ?_ ?_ ?_
  · exact passiveReady_ppt I D sid deflt u w t v a hm htl hk hs
      (passiveDraw_fields I D sid deflt u w t v htl hm a R A B O idx wa nw cold hk hs hd msgFull)
  · let z := fun x => passiveLocal I c deflt (k x) (st x)
    have h0 := (passiveSplit D t v htl hm hk z hp).1
    exact passiveStep_party_ppt I D sid deflt T tl matrix port circuit p Prod.fst u t v htl hm hd hk hs hr
      (readyValue_ppt D sid u w t v htl hm a R A B O idx wa nw cold hk hs (fun x => (z x).1) h0)
  · exact passiveStep_network I D sid c deflt port circuit p Prod.fst u t hk hs hr hp
      (schedule_fields I D sid deflt u w t v htl hm a R A B O idx wa nw cold hk hs hr hd msgFull)

theorem passiveController_fields (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htl : UniformCode tl) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tl j)))
    (hd : ComputableInPolyTime (fun j => word
      (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (deflt j)) encUnary encBits)
    (msgFull : ∀ j, Function.Surjective (D j).message.enc)
    (fields : HonestFields (T := T) (D := D) (tail := tl) I.enc I.key)
    (err : ℕ → NNReal) (negl : Negligible err)
    (bound : ∀ k, (honestCoinsDraw t fields).error k ≤ (err k : ENNReal))
    (p : Polynomial ℕ) :
    Nonempty (passiveController I D sid port circuit p) :=
  passive_of_body I D sid _ deflt (passiveFromFields I t v htl hm fields err negl bound)
    a.norm u.addr u.ans (uniform_honestPrefix t v htl hm).valid hd p
    (passiveBody_fields I D sid deflt u w t v htl hm a R A B O idx wa nw cold hd msgFull p)

end QromOT.BatchOT.Global.CertifiedProfile
