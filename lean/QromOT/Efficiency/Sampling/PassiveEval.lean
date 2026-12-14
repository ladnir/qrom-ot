import QromOT.Efficiency.Sampling.PassiveReady

/-! # Lowering the passive gate after the sampled preparation -/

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
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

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

def passiveStep (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (tag : (Unit ⊕ Unit) ⊕ Bool) (w m : List Bool) :=
  rawStep port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckHonest circuit k (I.hide k) (I.enc k) (I.key k) k (p.eval k))
    (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k))
      ((Equiv.prodAssoc _ _ _).symm) (c k) (d k))
    (fun _ => Fin.valEmbedding) r (tag,m) w

theorem passiveEval_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : List Bool) :
    passiveStep I D sid c d port circuit p r (.inr false) w m =
    (ProbOracleComp.sample (passiveReady I sid c d port sidCode coords r.secParam w) >>=
      issuePrepared sid circuit p r w) := by
  dsimp only [passiveStep,rawStep,bodyStep]
  simp only [realJoint,jointWords,DepWordInterface.sum,CertifiedSetupWords.words,
    deckHonest,honestClean,StateT.run]
  erw [qLowerWith_bind,qLowerWith_sample]
  erw [map_bind]
  simp only [passiveReady,ProbOracleComp.sample_map,bind_map_left]
  apply congrArg (Bind.bind _)
  funext z
  erw [qLowerWith_bind,qLowerWith_pure,bind_pure_comp,Functor.map_map]
  rfl

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem issuePrepared_ppt
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : X → PPTParam 0)
    (u : PublicWords sidCode coords sid)
    (hk : ComputableInPolyTime (fun x => (r x).secParam) enc encUnary)
    (ht : ComputableInPolyTime st enc encBits) :
    IsOraclePPTOn (encProd enc prepEnc) (encProd encBits encBits) (fun x : X × Prepared =>
      issuePrepared sid circuit p (r x.1) (st x.1) x.2) := by
  have z := snd enc prepEnc
  have i := fst enc prepEnc
  have h := guarded_ppt circuit ((snd encBits (doubleEncoding encUnary)).comp z)
    (((unary_eval p).comp hk).comp i) WordInterface.empty
    (emptyLend 0) (fun x => (r x.1).replyBound)
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => ((r x).secParam,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  have keep := bitsAppend (ComputableInPolyTime.delimit.comp
    ((fst encBits (doubleEncoding encUnary)).comp z)) (hh.comp i)
  unfold issuePrepared
  exact h.map_with ((const []).prod (keep.comp (fst _ encUnit)))

end QromOT.BatchOT.Global.CertifiedProfile
