import QromOT.Efficiency.Sampling.PassiveWrite

/-! # Strict bounds for both setup operations of the passive test -/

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

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem passiveWrite_ppt (port : KeyReplyPort F)
    (u : PublicWords sidCode coords sid)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (hr : IsPPTOn enc prepEnc (fun x => passiveReady I sid c d port sidCode coords (k x) (st x))) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      passiveWrite I sid c d port sidCode coords (k x) (st x) (msg x)) := by
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x)
  have hp := u.program hk ht hm tab (fun _ _ _ => rfl)
  have hy := (normalize_ppt c d hc hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp ht)))
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => (k x,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  have hf : ComputableInPolyTime (fun x => encBool (portResult sid (tab x) (st x) (msg x)).1)
      enc encBits := hp.fst'.of_enc_eq fun _ => rfl
  have hb := (hf.prod (bitsAppend (ComputableInPolyTime.delimit.comp hy) hp.snd')).isOraclePPTOn
    (Operation := DeviceOperation ⊕ Empty)
  have i := fst enc prepEnc
  have j := (fst encBits (doubleEncoding encUnary)).comp (snd enc prepEnc)
  have hpost := (hf.comp i).prod (bitsAppend (ComputableInPolyTime.delimit.comp j) (hp.snd'.comp i))
  have hg := (hr.isOraclePPTOn (Operation := DeviceOperation ⊕ Empty)).map_with
    (f := fun x (z : Prepared) => (encBool (portResult sid (tab x) (st x) (msg x)).1,
      Encoding.delimit z.1 ++ (portResult sid (tab x) (st x) (msg x)).2))
    (output := encProd encBits encBits)
    hpost
  exact (IsOraclePPTOn.ite (ComputableInPolyTime.decide_eq' hp.snd' hh) hb hg).of_eq fun x => by
    simp only [passiveWrite]
    rfl

theorem passiveGlobal_ppt (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : X → PPTParam 0)
    (u : PublicWords sidCode coords sid)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hk : ComputableInPolyTime (fun x => (r x).secParam) enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (hr : IsPPTOn enc prepEnc (fun x => passiveReady I sid c d port sidCode coords
      (r x).secParam (st x))) (tag : Bool) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      passiveStep I D sid c d port circuit p (r x) (.inr tag) (st x) (msg x)) := by
  cases tag
  · exact (hr.isOraclePPTOn.bind_with (second := fun x => issuePrepared sid circuit p (r x) (st x))
      (issuePrepared_ppt sid circuit p r u hk ht)).of_eq fun x =>
        (passiveEval_eq I D sid c d port circuit p (r x) (st x) (msg x)).symm
  · exact (passiveWrite_ppt I sid c d port u hc hd hk ht hm hr).of_eq fun x =>
      (passiveWrite_eq I D sid c d port circuit p (r x) (st x) (msg x)).symm

end QromOT.BatchOT.Global.CertifiedProfile
