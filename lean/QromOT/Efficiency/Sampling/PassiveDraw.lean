import QromOT.Efficiency.Sampling.TakePPT

/-! # Preparing the gate descriptor requires only the private transition

Encode the returned state and cache. Everything else required by the
quantum gate is computed from that word and the existing header.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table]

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

open CertifiedRows CertifiedFixedCodec HonestQPTFrame
variable {matrix : ∀ j, BitCode (F j).RowPub}
    {tail : ∀ j, BitCode (I.hide j).Tail}
    {T : ∀ j, HonestQPTState.TapeFields (F j)}

def postDrawCode (k : ℕ) :
    (PassiveReads.Small (F k) × Compact.PassiveReduction.State (I.hide k)) ↪ List Bool where
  toFun z := word (c k) (z.2,some z.1)
  inj' := by
    rintro ⟨v,a⟩ ⟨u,b⟩ h
    have e := (word (c k)).injective h
    cases e
    rfl

variable [∀ j, Nonempty (F j).Row]

omit [∀ k, Nonempty (F k).Table] in
theorem privateDescriptor_ppt (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (hm : UniformCode matrix)
    (htail : UniformCode tail)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (tab : ∀ x, FixedTables.Tables (F (k x)))
    (z : ∀ x, PassiveReads.Small (F (k x)) × Compact.PassiveReduction.State (I.hide (k x)))
    (hword : ComputableInPolyTime (fun x =>
      word (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)))
        ((z x).2, some (z x).1)) enc encBits) :
    ComputableInPolyTime (fun x => honestInput (S := fun _ => Sid) (b := fun _ => s)
        (fun _ => sidCode) coords (fun _ => sid) (k x) (bankInput (st x))
        (readyValue (I.hide (k x)) (tab x).main (tab x).bind (parseHeader port (k x) (st x)).2 (z x).2).1
        (z x).1 (history (F (k x)) Sid (st x))) enc (doubleEncoding encUnary) := by
  let inner := fun j => honestInner (F j) (T j) (D j) (tail j) (matrix j)
  let front := fun j => passiveFront (F j) (D j)
  let c := fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)
  have hh : HasWidth inner := by
    have hw : HasWidth c := (uniform_honestPrefix t v htail hm).width
    have hf : HasWidth front := (uniform_passiveFront t v).width
    refine (unary_sub' hw hf).of_enc_eq ?_
    intro j
    change _ = encUnary (((inner j).width + (front j).width) - (front j).width)
    rw [Nat.add_sub_cancel]
  let pair := fun y => ((z y).2,some (z y).1)
  have hl := projectLeft (v := pair) (c := fun y => inner (k y))
    (d := fun y => front (k y)) (hh.comp hk) hword
  have hr := projectRight (v := pair) (c := fun y => inner (k y))
    (d := fun y => front (k y)) (hh.comp hk) hword
  have he := takeWrites_ppt (tail := tail) t v hm hk
    (fun y => (tab y).main) (fun y => (tab y).bind) (fun y => (parseHeader port (k y) (st y)).2)
    (fun y => (z y).2) (a.parsed hk hs) hl
  have hp := hashPrefix_ppt t hk (fun y => (z y).1) hr
  exact passiveDescriptor_fields D sid u w t a hk hs _ (fun y => (z y).1) he hp

end QromOT.BatchOT.Global.CertifiedProfile
