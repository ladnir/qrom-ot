import QromOT.Efficiency.Sampling.Port

/-! # The programming branch of the corrupt-sender reduction -/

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

def senderLocal (k : ℕ) (w : List Bool) :=
  readWord (c k) (d k) (undelimit (payload w))

def senderProgram (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w m : List Bool) :=
  let y := senderLocal c d k w
  let tab := deckTables (S := fun _ => Sid) (s := fun _ => s)
    (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
    k (parseHeader port k w) y.1
  let res := portResult sid tab w m
  (encBool res.1,Encoding.delimit (word (c k) y) ++ res.2)

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed] in
theorem senderProgram_ppt (port : KeyReplyPort F)
    (u : PublicWords sidCode coords sid)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x => senderProgram sid c d port sidCode coords (k x) (st x) (msg x))
      enc (encProd encBits encBits) := by
  let tab := fun x => deckTables (S := fun _ => Sid) (s := fun _ => s)
    (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
    (k x) (parseHeader port (k x) (st x)) (senderLocal c d (k x) (st x)).1
  have hp := u.program hk ht hm tab (by
    intro x j hj
    unfold tab deckTables
    exact Function.update_of_ne hj _ _)
  have hy := (normalize_ppt c d hc hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp ht)))
  have hf : ComputableInPolyTime (fun x => encBool (portResult sid (tab x) (st x) (msg x)).1)
      enc encBits := hp.fst'.of_enc_eq fun _ => rfl
  exact hf.prod (bitsAppend (ComputableInPolyTime.delimit.comp hy) hp.snd')

theorem senderProgram_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : List Bool) :
    rawStep port (realJoint F D sid) (realPresentation F D sid).lend
      (fun k => deckSender circuit k (I.key k) k (p.eval k))
      (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (c k) (d k))
      (fun _ => Fin.valEmbedding) r (.inr true,m) w =
    pure (senderProgram sid c d port sidCode coords r.secParam w m) := by
  dsimp only [rawStep,bodyStep]
  simp only [realJoint,jointWords,DepWordInterface.sum,CertifiedSetupWords.words,
    deckSender,senderWith,StateT.run]
  rfl

end QromOT.BatchOT.Global.CertifiedProfile
