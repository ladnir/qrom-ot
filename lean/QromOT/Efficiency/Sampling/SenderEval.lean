import QromOT.Efficiency.Sampling.SenderProgram
import QromOT.Efficiency.Sampling.PatchTime
import QromOT.Efficiency.Oracle.Gate.Guard

/-! # The evaluation branch of the corrupt-sender reduction -/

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
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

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

def senderPatch (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) :=
  targetPatch sid (initialAnswer sidCode coords sid k w)
    (parseHeader port k w).2 (senderLocal c d k w).1

def senderDescriptor (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) : DoubleParameters ℕ :=
  (((k,bankInput w),CertifiedReplay.frame (senderPatch sid c d port sidCode coords k w)),
    CertifiedReplay.frame (history (F k) Sid w))

def keepSender (Sid : Type) [Session Sid] (k : ℕ) (w : List Bool) :=
  Encoding.delimit (word (c k) (senderLocal c d k w)) ++
    (cacheCode (A (F k) Sid) (B (F k))).enc (history (F k) Sid w)

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed] in
theorem senderDescriptor_ppt
    (u : PublicWords sidCode coords sid) (port : KeyReplyPort F)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hfirst : ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (firstWrites (senderLocal c d (k x) (st x)).1
        (parseHeader port (k x) (st x)).2)) enc encBits)
    (hrows : ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (setupWrites (parseHeader port (k x) (st x)).2
        (setupRows (F (k x))))) enc encBits) :
    ComputableInPolyTime (fun x => senderDescriptor sid c d port sidCode coords (k x) (st x))
      enc (doubleEncoding encUnary) := by
  apply u.inputs hk ht (fun x => senderPatch sid c d port sidCode coords (k x) (st x))
  simp only [senderPatch,targetPatch,cache_append]
  exact bitsAppend (u.patch hk ht _ hfirst) (u.patch hk ht _ hrows)

theorem senderEval_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : List Bool) :
    rawStep port (realJoint F D sid) (realPresentation F D sid).lend
      (fun k => deckSender circuit k (I.key k) k (p.eval k))
      (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (c k) (d k))
      (fun _ => Fin.valEmbedding) r (.inr false,m) w =
    (fun _ => ([],keepSender c d Sid r.secParam w)) <$>
      qLowerWith WordInterface.empty (emptyLend 0)
        (WirePos.frame (Fin.valEmbedding : Fin (p.eval r.secParam) ↪ ℕ)
          (A (F r.secParam) Sid + B (F r.secParam)) (Equiv.refl _))
        r.replyBound ((compile circuit
          (senderDescriptor sid c d port sidCode coords r.secParam w)).issue (p.eval r.secParam)) := by
  dsimp only [rawStep,bodyStep]
  simp only [realJoint,jointWords,DepWordInterface.sum,CertifiedSetupWords.words,
    deckSender,senderWith,StateT.run]
  erw [qLowerWith_bind]
  simp only [qLowerWith_pure,bind_pure_comp,Functor.map_map]
  rfl

theorem senderEval_ppt (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : X → PPTParam 0)
    (u : PublicWords sidCode coords sid)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime (fun x => (r x).secParam) enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hdesc : ComputableInPolyTime (fun x =>
      senderDescriptor sid c d port sidCode coords (r x).secParam (st x))
      enc (doubleEncoding encUnary)) (msg : X → List Bool) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      rawStep port (realJoint F D sid) (realPresentation F D sid).lend
        (fun k => deckSender circuit k (I.key k) k (p.eval k))
        (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (c k) (d k))
        (fun _ => Fin.valEmbedding) (r x) (.inr false,msg x) (st x)) := by
  have h := guarded_ppt circuit hdesc ((unary_eval p).comp hk) WordInterface.empty
    (emptyLend 0) (fun x => (r x).replyBound)
  have hy := (normalize_ppt c d hc hd).comp
    (g := fun x => ((r x).secParam,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp ht)))
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => ((r x).secParam,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  have keep := bitsAppend (ComputableInPolyTime.delimit.comp hy) hh
  refine (h.map_with (f := fun x _ => (([] : List Bool),keepSender c d Sid (r x).secParam (st x)))
    (output := encProd encBits encBits) ((const []).prod (keep.comp (fst enc encUnit)))).of_eq ?_
  intro x
  exact (senderEval_eq I D sid c d port circuit p (r x) (st x) (msg x)).symm

end QromOT.BatchOT.Global.CertifiedProfile
