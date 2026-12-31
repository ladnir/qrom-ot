import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.PassiveDispatch
import QromOT.Efficiency.Sampling.PrivateReady
import QromOT.Efficiency.Reduction.Codec.WarmPartyExact

/-! # Lowering the passive test party call -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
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

open CertifiedFixedCodec HonestQPTFrame CertifiedNetworkCodecs CertifiedRows CertifiedPrivate
open HonestQPTState (TapeFields)
open QromOT.BatchOTq.Passive (inputP)
open private uniform_sum from QromOT.Efficiency.Reduction.Codec.HonestUniform

variable (T : ∀ k, TapeFields (F k))
variable (tail : ∀ k, BitCode (I.hide k).Tail)
variable (matrix : ∀ k, BitCode (F k).RowPub)

def passivePartyValue (port : KeyReplyPort F) (sidCode : Sid ↪ BitString s)
    (coords : ∀ k, Codecs (F k)) (k : ℕ) (w m : List Bool) :
    Option (OTOutput (F k).Output) × HonestPublicState (I.hide k) :=
  let y := passiveLocal I c d k w
  let tab := passiveTables sid sidCode coords k w sid
  let v := readyValue (I.hide k) tab.main tab.bind (parseHeader port k w).2 y.1
  let q := readWord (partyRequest (F k) (D k)) (0,.query) m
  let a := inputP q.1 q.2 (v.2.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
  (a.1,(.inr (v.1,Warm.erase a.2),y.2))

theorem passiveParty_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid)) (p : Polynomial ℕ)
    (r : PPTParam 0) (w m : List Bool) :
    passiveStep I D sid c d port circuit p r (.inl (.inl ())) w m =
      pure (let a := passivePartyValue I D sid c d port sidCode coords r.secParam w m
        (word (partyReply (F r.secParam) (D r.secParam)) a.1,
          Encoding.delimit (word (c r.secParam) a.2) ++
            (cacheCode (A (F r.secParam) Sid) (B (F r.secParam))).enc (history (F r.secParam) Sid w))) := by
  rfl

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem passivePartyValue_ppt (port : KeyReplyPort F) (u : PublicWords sidCode coords sid)
    (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hmatrix : UniformCode matrix)
    (hd : ComputableInPolyTime (fun k => word (honestPrefix (F k) (T k) (D k) (tail k) (matrix k)) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (hready : ComputableInPolyTime (fun x =>
      let tab := passiveTables sid sidCode coords (k x) (st x) sid
      let y := passiveLocal I (fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)) d (k x) (st x)
      word ((honestWrites (F (k x)) (matrix (k x))).prod (honestWarm (F (k x)) (D (k x))))
        (readyValue (I.hide (k x)) tab.main tab.bind (parseHeader port (k x) (st x)).2 y.1)) enc encBits) :
    ComputableInPolyTime (fun x =>
      let a := passivePartyValue I D sid (fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j))
        d port sidCode coords (k x) (st x) (msg x)
      (word (partyReply (F (k x)) (D (k x))) a.1,
        Encoding.delimit (word (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) a.2) ++
          (cacheCode (A (F (k x)) Sid) (B (F (k x)))).enc (history (F (k x)) Sid (st x)))) enc
      (encProd encBits encBits) := by
  let c' j := honestPrefix (F j) (T j) (D j) (tail j) (matrix j)
  let yl x := passiveLocal I c' d (k x) (st x)
  let ready x := let tab := passiveTables sid sidCode coords (k x) (st x) sid
    readyValue (I.hide (k x)) tab.main tab.bind (parseHeader port (k x) (st x)).2 (yl x).1
  let q x := readWord (partyRequest (F (k x)) (D (k x))) (0,.query) (msg x)
  let result x := inputP (q x).1 (q x).2 ((ready x).2.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
  have wWrite := (uniform_honestWrites t v hmatrix).width
  have wWarm := (uniform_honestWarm t v).width
  have wCold := (uniform_honestCoins t v htail).width
  have hy := (normalize_ppt c' d (uniform_honestPrefix t v htail hmatrix).valid hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp hs)))
  have wi : HasWidth (fun j => honestInner (F j) (T j) (D j) (tail j) (matrix j)) := by
    unfold honestInner
    exact (uniform_sum (uniform_honestCoins t v htail)
      ((uniform_honestWrites t v hmatrix).prod (uniform_honestWarm t v))).width
  have hfront := projectRight (v := yl) (wi.comp hk) hy
  have hwrite := projectLeft (v := ready) (wWrite.comp hk) hready
  have hwarm := projectRight (v := ready) (wWrite.comp hk) hready
  have hq := (normalize_ppt (fun j => partyRequest (F j) (D j)) (fun _ => (0,.query))
    (valid_partyRequest F D t.n t.message v.message) (defaultRequest_ppt F D t.n t.message)).comp (hk.prod hm)
  have ha := warmPartyWord_lift t hk hq hwarm
  have ha' : ComputableInPolyTime (fun x =>
        (word (partyReply (F (k x)) (D (k x))) (result x).1,
          word (honestWarm (F (k x)) (D (k x))) (Warm.erase (result x).2))) enc (encProd encBits encBits) := by
    refine ha.of_enc_eq ?_
    intro x
    exact congrArg (encProd encBits encBits)
      (warmPartyWord_exact (D (k x)) (ready x).2 (q x).1 (q x).2 QromOT.BatchOTq.dfltTable (fun _ => 0)).symm
  have hstate := injectRight wCold (width_prod wWrite wWarm) hk
    (fun x => ((ready x).1,Warm.erase (result x).2))
    ((bitsAppend hwrite ha'.snd').of_enc_eq fun x => congrArg encBits (CertifiedPartyUniform.word_prod _ _ _))
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => (k x,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp hs)))
  refine (ha'.fst'.prod (bitsAppend (ComputableInPolyTime.delimit.comp (bitsAppend hstate hfront)) hh)).of_enc_eq ?_
  intro x
  rw [passivePartyValue]
  dsimp only [c',yl,ready,result,q,honestPrefix,Function.comp_apply]
  rw [CertifiedPartyUniform.word_prod]
  rfl

theorem passiveStep_party_ppt (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid)) (p : Polynomial ℕ)
    (r : X → PPTParam 0) (u : PublicWords sidCode coords sid)
    (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htail : UniformCode tail) (hmatrix : UniformCode matrix)
    (hd : ComputableInPolyTime (fun k => word (honestPrefix (F k) (T k) (D k) (tail k) (matrix k)) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime (fun x => (r x).secParam) enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) (hm : ComputableInPolyTime msg enc encBits)
    (hready : ComputableInPolyTime (fun x =>
      let k := (r x).secParam
      let tab := passiveTables sid sidCode coords k (st x) sid
      let y := passiveLocal I (fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)) d k (st x)
      word ((honestWrites (F k) (matrix k)).prod (honestWarm (F k) (D k)))
        (readyValue (I.hide k) tab.main tab.bind (parseHeader port k (st x)).2 y.1)) enc encBits) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x => passiveStep I D sid
      (fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)) d port circuit p
      (r x) (.inl (.inl ())) (st x) (msg x)) :=
  (passivePartyValue_ppt I D sid d T tail matrix port u t v htail hmatrix hd hk hs hm hready).isOraclePPTOn.of_eq
    (fun x => (passiveParty_eq I D sid _ d port circuit p (r x) (st x) (msg x)).symm)

end QromOT.BatchOT.Global.CertifiedProfile
