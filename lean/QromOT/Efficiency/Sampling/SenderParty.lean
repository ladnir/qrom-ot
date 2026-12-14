import QromOT.Efficiency.Sampling.Reader
import QromOT.Efficiency.Reduction.Codec.PartyExact

/-! # Party input calls in the sender reduction -/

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

open CertifiedFixedCodec HonestQPTFrame CertifiedRows

open CertifiedNetworkCodecs (partyRequest partyReply)
variable (T : ∀ k, HonestQPTState.TapeFields (F k))

def senderCode (k : ℕ) := senderPrefix (F k) (T k) (D k)

def senderParty (k : ℕ) (w m : List Bool) :=
  let y := senderLocal (senderCode D T) d k w
  let x := readWord (partyRequest (F k) (D k)) (0,.query) m
  let r := senderPartyWord (T k) (D k) (word (senderCode D T k) y)
    (word (partyRequest (F k) (D k)) x)
  (r.1,Encoding.delimit r.2 ++
    (cacheCode (A (F k) Sid) (B (F k))).enc (history (F k) Sid w))

theorem senderParty_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : List Bool) :
    rawStep port (realJoint F D sid) (realPresentation F D sid).lend
      (fun k => deckSender circuit k (I.key k) k (p.eval k))
      (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (senderCode D T k) (d k))
      (fun _ => Fin.valEmbedding) r (.inl (.inl ()),m) w =
    pure (senderParty (Sid := Sid) D d T r.secParam w m) := by
  dsimp only [senderParty,senderCode]
  rw [senderPartyWord_exact]
  rfl

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed] in
theorem senderParty_ppt (u : PublicWords sidCode coords sid)
    (t : FieldWidths F D T) (v : FieldValidity F D T)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x => senderParty (Sid := Sid) D d T (k x) (st x) (msg x))
      enc (encProd encBits encBits) := by
  have hy := (normalize_ppt (senderCode D T) d (uniform_senderPrefix t v).valid hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp ht)))
  have hm' := (normalize_ppt (fun k => partyRequest (F k) (D k)) (fun _ => (0,.query))
    (valid_partyRequest F D t.n t.message v.message) (defaultRequest_ppt F D t.n t.message)).comp
    (hk.prod hm)
  have h := (senderPartyWord_ppt t (uniform_senderCoins t v).width).comp (hk.prod (hy.prod hm'))
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => (k x,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  exact h.fst'.prod (bitsAppend (ComputableInPolyTime.delimit.comp h.snd') hh)

end QromOT.BatchOT.Global.CertifiedProfile
