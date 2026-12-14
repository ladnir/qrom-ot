import QromOT.Efficiency.Sampling.FinishPrefix
import QromOT.Efficiency.Sampling.PassiveLink
import QromOT.Efficiency.Sampling.BaseReader

/-! # The preparation draw at an empty passive cache -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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

open QromOT.BatchOTq.Passive
variable {P : Params} {H : Receiver.Rows.RowHiding P}

theorem prepare_empty [Nonempty P.Table] (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s : Compact.PassiveReduction.State H) :
    let p := readyValue H base.main base.bind ch s
    (prepareHonest H base ch none).run s =
      (fun y => (after base (hasPrefix p.2) y, Sum.inr (p.1, (nextPrefix (hasPrefix p.2) y).2))) <$>
        (Prod.snd <$> warmNet (.deliver 1) p.2) := by
  dsimp only
  rw [prepareHonest,StateT.run_map,fetch_ready,Functor.map_map,Functor.map_map]
  rfl

omit [∀ k, Nonempty (F k).Row] in
theorem prepare_word [∀ j, Nonempty (F j).Table]
    (u : PublicWords sidCode coords sid)
    (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hm : UniformCode matrix)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (ch : ∀ x, CorruptSender.Lattice.Challenge (F (k x)))
    (s₀ : ∀ x, Compact.PassiveReduction.State (hide (k x)))
    (hp : ComputableInPolyTime (fun x =>
      let base := passiveTables sid sidCode coords (k x) (st x) sid
      word ((honestWrites (F (k x)) (matrix (k x))).prod (honestWarm (F (k x)) (D (k x))))
        (readyValue (hide (k x)) base.main base.bind (ch x) (s₀ x))) enc encBits)
    (hw : ∀ y : ∀ x, Warm (F (k x)),
      ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (y x)) enc encBits →
      IsPPTOn enc encBits (fun x => word (honestWarm (F (k x)) (D (k x))) <$>
        (Prod.snd <$> warmNet (.deliver 1) (y x)))) :
    IsPPTOn enc encBits (fun x =>
      let base := passiveTables sid sidCode coords (k x) (st x) sid
      (fun z => word (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)))
        (z.2,some z.1)) <$> (prepareHonest (hide (k x)) base (ch x) none).run (s₀ x)) := by
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x)
  let p := fun x => readyValue (hide (k x)) (tab x sid).main (tab x sid).bind (ch x) (s₀ x)
  let Y := fun x => Warm (F (k x))
  let code := fun x => word (honestWarm (F (k x)) (D (k x)))
  simp only [CertifiedPartyUniform.word_prod] at hp
  obtain ⟨hd,hy⟩ := splitAppend (by simp only [length_word]; exact (uniform_honestWrites t v hm).width.comp hk) hp
  have hb := (slots t v hk hy).hit
  have i := sigmaFst enc code
  let r : CertifiedPrivate.Reader sid (encSigma enc code) (fun y : Σ x, Y x => k y.1)
      (fun y => tab y.1) :=
    ⟨fun y => baseReader sid sidCode coords (k y.1) (st y.1),
      baseReader_ppt (k := fun y : Σ x, Y x => k y.1) (st := fun y => st y.1) sid u (hk.comp i) (hs.comp i),
      fun y => baseReader_eq sid sidCode coords (k y.1) (st y.1)⟩
  have idraw : ComputableInPolyTime (fun y : Σ x, Y x => word (honestWarm (F (k y.1)) (D (k y.1))) y.2) (encSigma enc code) encBits := readDraw enc code
  have out := CertifiedPrivate.Reader.finishPrefix (k := fun y : Σ x, Y x => k y.1) (tab := fun y => tab y.1) r (y := fun y => y.2) t v htail hm (hk.comp i)
    u.addr (hb.comp i) (fun y => (p y.1).1) (hd.comp i) idraw
  have run := mapDraw (code := code) (out := encBits)
    (draw := fun x => Prod.snd <$> warmNet (.deliver 1) (p x).2) _ (hw (fun x => (p x).2) hy) out
  refine run.congr fun x => ?_
  dsimp only
  simp only [prepare_empty,Functor.map_map,Function.comp_apply]
  rfl

end QromOT.BatchOT.Global.CertifiedProfile
