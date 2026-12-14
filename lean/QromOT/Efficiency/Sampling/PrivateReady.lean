import QromOT.Efficiency.Sampling.Initialize
import QromOT.Efficiency.Sampling.TakePPT

/-! # Eager private state of the actual honest-party reduction -/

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

theorem readyValue_ppt (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tail j)))
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits)
    (s₀ : ∀ x, Compact.PassiveReduction.State (hide (k x)))
    (h0 : ComputableInPolyTime (fun x => word
      (honestInner (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) (s₀ x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      let base := passiveTables sid sidCode coords (k x) (st x) sid
      word ((honestWrites (F (k x)) (matrix (k x))).prod (honestWarm (F (k x)) (D (k x))))
        (readyValue (hide (k x)) base.main base.bind (parseHeader port (k x) (st x)).2 (s₀ x)))
      enc encBits := by
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x) sid
  let ch := fun x => (parseHeader port (k x) (st x)).2
  let init := fun (x : X) (y : Coins (hide (k x))) =>
    readyValue (hide (k x)) (tab x).main (tab x).bind (ch x) (.inl y)
  have wc := (uniform_honestCoins t v htail).width
  have ww := ((uniform_honestWrites t v hm).prod (uniform_honestWarm t v)).width
  refine (initialize_ppt wc ww cold hk s₀ init h0 ?_).of_enc_eq ?_
  case refine_2 =>
    intro x
    cases s₀ x <;> rfl
  intro c hc
  let data := fun x => (init x (c x)).1
  have hd := takeWrites_ppt (tail := tail) t v hm hk (fun x => (tab x).main)
    (fun x => (tab x).bind) ch (fun x => .inl (c x)) (a.parsed hk hs) (injectLeft wc ww hk c hc)
  let bank := fun x => privateTables sid sidCode coords (k x) (st x) (data x)
  let r : CertifiedPrivate.Reader sid enc k bank :=
    ⟨fun x => tableReader sid sidCode coords (privateInput sid sidCode coords (k x) (st x) (data x)),
      privateReader_ppt D sid u w t a hk hs data hd,
      fun x => privateReader_eq sid sidCode coords (k x) (st x) (data x)⟩
  have hv := r.view R A B O idx t wa nw hk (viewFields t hk hc)
  have hv' := start_ppt t v hk
    (fun x => prepareView (bank x sid).main (bank x sid).bind (c x)) hv
  refine (bitsAppend hd hv').of_enc_eq ?_
  intro x
  unfold init
  rw [initialView_eq,CertifiedPartyUniform.word_prod]
  rfl

end QromOT.BatchOT.Global.CertifiedProfile
