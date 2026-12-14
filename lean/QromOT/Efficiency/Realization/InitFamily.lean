import QromOT.Efficiency.Realization.Family
import QromOT.Efficiency.Passive.InitSamplers
import QromOT.Efficiency.Execution.FullBranch
import QromOT.Efficiency.Reduction.Codec.WarmUniform

/-! Strict global deployment from scalar sampler, field and corruption-branch algorithms. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictInitFamily

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq Receiver.Rows AuthenticatedLayout CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort)
open HonestQPTFrame (FieldWidths FieldValidity)
open HonestQPTState (TapeFields sendCoins recvCoins)
open CertifiedFixedCodec (UniformCode)
open SimQPT (WidthFields FieldImages NativeState stateCode)
open SimQPTExplicit
open HonestQPTFamily (Data WordAlgorithms)
open Turing.MultiTapeTM DepWordInterface CertifiedResample

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

theorem simWidths (w : FieldWidths F D T) (t : CertifiedPartyUniform.HasWidth tail) : WidthFields F T D H tail where
  rows := w.rows
  checks := w.checks
  outputs := w.n
  digest := w.digest
  label := w.label
  key := w.key
  pad := w.pad
  seed := w.seed
  salt := w.salt
  offset := w.offset
  outSalt := w.outSalt
  rowCt := w.rowCt
  odd := w.odd
  enc := w.encryption
  keygen := w.keygen
  message := w.message
  outSeed := w.outSeed
  tail := t

theorem simImages (v : FieldValidity F D T) (t : CertifiedPartyUniform.HasValidation tail) : FieldImages F T D H tail where
  label := v.label
  key := v.key
  pad := v.pad
  seed := v.seed
  salt := v.salt
  offset := v.offset
  outSalt := v.outSalt
  rowCt := v.rowCt
  odd := v.odd
  enc := v.encryption
  keygen := v.keygen
  message := v.message
  outSeed := v.outSeed
  tail := t

private theorem unaryBound {g : ℕ → ℕ} (h : ComputableInPolyTime g encUnary encUnary) :
    PolynomiallyBounded g := by
  apply PolyBounded.polynomiallyBounded
  change PolyBounded (fun a : ℕ => a) (fun a => g a)
  simpa only [encUnary_apply,List.length_replicate] using h.polyBounded_length

theorem netBounds (w : FieldWidths F D T) : CertifiedNetworkWidths.PrimitiveBounds F D :=
  ⟨unaryBound w.rows,unaryBound w.checks,unaryBound w.n,unaryBound w.key,unaryBound w.pad,
    unaryBound w.salt,unaryBound w.offset,unaryBound w.rowCt,unaryBound w.outSeed,unaryBound w.outSalt,
    unaryBound w.message⟩

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, Codecs (F k)} {port : KeyReplyPort F}
  (r : ReductionFields I D sid port sidCode coords) (B : Data F)

def defaults : ∀ k, Defaults (F k) := fun k => ⟨r.read.fallback k,r.seed.val k⟩

abbrev draw (a : PassiveQPTInit.ScalarAccuracy r.passive) (b : Tapes I B) : Samplers I sid :=
  PassiveQPTInit.samplers I sid r.sizes r.passive a B b

structure RealTapeWords where
  seed : ComputableInPolyTime (fun k => word (F k).seedCode (B.seed k)) encUnary encBits
  defaultSend : ComputableInPolyTime (fun k => word (sendCoins (F k) (r.tapes k)) (B.defaultSend k))
    encUnary encBits
  defaultRecv : ComputableInPolyTime (fun k => word (recvCoins (F k) (r.tapes k) (D k)) (B.defaultRecv k))
    encUnary encBits
  sendDraw : IsPPTOn (encPPTParam 2) encBits
    (fun p => word (sendCoins (F p.secParam) (r.tapes p.secParam)) <$> B.sendDraw p.secParam)
  recvDraw : IsPPTOn (encPPTParam 2) encBits
    (fun p => word (recvCoins (F p.secParam) (r.tapes p.secParam) (D p.secParam)) <$> B.recvDraw p.secParam)
  table : r.read.fallback = B.table

def realAlgorithms (a : RealTapeWords I D sid r B) : WordAlgorithms B D r.tapes sid r.read :=
  ⟨r.sizes,r.images,r.localWidths,r.alg,r.crypt,r.odd,r.index,a.seed,a.defaultSend,a.defaultRecv,
    a.sendDraw,a.recvDraw,a.table⟩

omit [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key] in theorem assembledHandle (a : PassiveQPTInit.ScalarAccuracy r.passive) (b : Tapes I B)
    (fallback : ∀ k C, NativeState I sid k C)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (stateCode I D sid r.tapes r.tail k C)
      (fallback k C)) encUnary encBits)
    (mask : PassiveQPT.MaskTails I.hide r.tail)
    (sender : branchPPT I D sid r.tapes r.tail (defaults I D sid r) (draw I D sid r B a b) fallback external {0})
    (receiver : branchPPT I D sid r.tapes r.tail (defaults I D sid r) (draw I D sid r B a b) fallback external {1}) :
    ExplicitHandlePPT I D sid r.tapes r.tail (defaults I D sid r) (draw I D sid r B a b) fallback external := by
  let W := simWidths r.sizes r.tailCode.width
  let V := simImages r.images r.tailCode.valid
  let ds := defaults I D sid r
  let sm := draw I D sid r B a b
  have hp := passive_branch I D sid r.tapes r.tail ds sm fallback external W V r.sizes r.images hd
    r.read r.alg r.crypt mask r.index r.localWidths (fun _ => rfl) r.seed.ppt
    (CertifiedFixedCodec.warmChoiceSampler_ppt r.sizes) (CertifiedFixedCodec.warmPairSampler_ppt r.sizes r.messageFull)
  have hf := full_branch I D sid r.tapes r.tail ds sm fallback external W V r.sizes r.images hd
  exact explicit_handle_from_cases I D sid r.tapes r.tail ds sm fallback external hp sender receiver hf

/-- Deploy the real protocol with field-level samplers and supply only the two
malicious corruption handlers. The other branches and initializer are compiled
from the same fields used by the reductions. -/
theorem strict_from_init (a : PassiveQPTInit.ScalarAccuracy r.passive) (b : Tapes I B)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (fallback : ∀ k C, NativeState I sid k C)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (stateCode I D sid r.tapes r.tail k C)
      (fallback k C)) encUnary encBits)
    (mask : PassiveQPT.MaskTails I.hide r.tail)
    (sender : branchPPT I D sid r.tapes r.tail (defaults I D sid r) (draw I D sid r B a b) fallback external {0})
    (receiver : branchPPT I D sid r.tapes r.tail (defaults I D sid r) (draw I D sid r B a b) fallback external {1})
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    {n m w : ℕ → ℕ} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I)
    (realWords : RealTapeWords I D sid r B) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((explicitReal D sid (LA := LA) external B).protocol k) k C)
      (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
      (CertifiedSetupWords.presentation F sid).lend HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external B) (ideal D sid (LA := LA) external) := by
  let W := simWidths r.sizes r.tailCode.width
  let V := simImages r.images r.tailCode.valid
  have init := PassiveQPTInit.samplers_init_ppt I sid r.sizes r.passive W a B b fallback
  have handle := assembledHandle I D sid external r B a b fallback hd mask sender receiver
  have width := ComputableInPolyTime.unary_add' r.read.addressWidth r.read.answerWidth
  exact strict_of_simulator I D sid external (defaults I D sid r) (draw I D sid r B a b) B
    coords sidCode format noise law hard rates b (netBounds r.sizes) r.sizes.n r.sizes.message
    r.images.message valid width hcap control fallback W V hd init handle circuit r r.read
    (realAlgorithms I D sid r B realWords)

end QromOT.BatchOT.Global.CertifiedStrictInitFamily
