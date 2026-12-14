import QromOT.Efficiency.Sampling.PassiveDispatch
import QromOT.Efficiency.Sampling.PreparePPT
import QromOT.Efficiency.Reduction.Codec.SenderNetwork

/-! # The passive network request as two classical draws -/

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

open CertifiedNetworkCodecs (realReply schedule Fields partyReply partyReply_width)
open CertifiedFixedCodec HonestQPTFrame CertifiedRows

def passiveScheduleDraw (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w m : Word) : ProbComp (Word × Word) := do
  let z ← passiveDraw I sid c d port sidCode coords k w
  let tab := passiveTables sid sidCode coords k w sid
  let q := readWord (schedule (F k) (D k)) (.read 0) (m.drop 1)
  let ((a,v),st) ← (scheduleHonest (I.hide k) tab (parseHeader port k w).2 q z.1).run z.2
  return (word (realReply (F k) (D k)) a,word (c k) (st,some v))

def passiveRoutedDraw (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w m : Word) : ProbComp (Word × Word) :=
  let cache := (cacheCode (A (F k) Sid) (B (F k))).enc (history (F k) Sid w)
  if m.headD false then
    (fun r => (true :: r.1, Encoding.delimit r.2 ++ cache)) <$>
      passiveScheduleDraw I D sid c d port sidCode coords k w m
  else
    pure (false :: List.replicate (partyReply (F k) (D k)).width false,
      Encoding.delimit (word (c k) (passiveLocal I c d k w)) ++ cache)

theorem passiveSchedule_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : Word) :
    passiveStep I D sid c d port circuit p r (.inl (.inr ())) w m =
      ProbOracleComp.sample (passiveRoutedDraw I D sid c d port sidCode coords r.secParam w m) := by
  have hn : word (partyReply (F r.secParam) (D r.secParam)) none =
      List.replicate (partyReply (F r.secParam) (D r.secParam)).width false := word_option_none _
  match m with
  | [] | false :: _ =>
    simp only [passiveRoutedDraw,List.headD_nil,List.headD_cons,Bool.false_eq_true,ite_false,
      ProbOracleComp.sample_pure]
    rw [← hn]
    rfl
  | true :: req =>
    dsimp only [passiveStep,rawStep,bodyStep]
    simp only [realJoint,jointWords,DepWordInterface.sum,CertifiedSetupWords.words,
      deckHonest,honestClean,StateT.run,passiveRoutedDraw,List.headD_cons,ite_true,
      passiveScheduleDraw,ProbOracleComp.sample_map,ProbOracleComp.sample_bind,
      ProbOracleComp.sample_pure]
    erw [qLowerWith_bind,qLowerWith_sample,map_bind,map_bind]
    apply congrArg (Bind.bind _)
    funext z
    erw [qLowerWith_bind,qLowerWith_sample,map_bind,map_bind]
    apply congrArg (Bind.bind _)
    funext a
    erw [qLowerWith_pure,map_pure]

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem routedDraw_ppt (port : KeyReplyPort F)
    (u : PublicWords sidCode coords sid)
    {T : ∀ k, HonestQPTState.TapeFields (F k)}
    (t : FieldWidths F D T)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (hy : ComputableInPolyTime (fun x => word (c (k x)) (passiveLocal I c d (k x) (st x))) enc encBits)
    (h : IsPPTOn enc (encProd encBits encBits) (fun x =>
      passiveScheduleDraw I D sid c d port sidCode coords (k x) (st x) (msg x))) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      passiveRoutedDraw I D sid c d port sidCode coords (k x) (st x) (msg x)) := by
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => (k x,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  have wr : HasWidth (fun k => partyReply (F k) (D k)) := by
    simpa only [HasWidth,partyReply_width] using unary_add' (const 2) (unary_mul' t.n t.message)
  let no := (bitsCons (const false) ((bitsReplicate false).comp (wr.comp hk))).prod
    (bitsAppend (ComputableInPolyTime.delimit.comp hy) hh)
  let i := fst enc (encProd encBits encBits)
  let j := snd enc (encProd encBits encBits)
  let yes := (bitsCons (const true) j.fst').prod
    (bitsAppend (ComputableInPolyTime.delimit.comp j.snd') (hh.comp i))
  exact IsPPTOn.cond ((headD false (encA := encBool)).comp hm) (h.map_with yes) no.isPPTOn

end QromOT.BatchOT.Global.CertifiedProfile
