import QromOT.Efficiency.Setup.Parsing
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert

/-! # Uniform resource interfaces for the setup word format -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSetupWords

open Cslib Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq

variable {Sid : Type} [Session Sid]

abbrev UniformQuery := ℕ × (Bool × List Bool)
abbrev encUniformQuery := encProd encUnary (encProd (encFinite Bool) encBits)

/-- Only entry validation depends on the growing protocol primitive fields.
Framing, scanning and origin normalization use one uniform program once an
encoded validity test is supplied. The test must recognize exactly the
range of the concrete typed entry code. -/
theorem uniform_requestNorm_of_entryValidation (P : ℕ → Params) (target : Sid)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      inCode (entryEnc (P x.1) target) x.2) (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : UniformQuery => (words P target).requestNormalize x.1 x.2.1 x.2.2)
      encUniformQuery encBits := by
  have hk : ComputableInPolyTime (Prod.fst : UniformQuery → ℕ) encUniformQuery encUnary :=
    ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (Prod.snd : UniformQuery → Bool × List Bool) encUniformQuery
      (encProd (encFinite Bool) encBits) := ComputableInPolyTime.snd _ _
  have hc : ComputableInPolyTime (fun x : UniformQuery => x.2.1) encUniformQuery (encFinite Bool) :=
    (ComputableInPolyTime.fst _ _).comp hx
  have hw : ComputableInPolyTime (fun x : UniformQuery => x.2.2) encUniformQuery encBits :=
    (ComputableInPolyTime.snd _ _).comp hx
  have ho : ComputableInPolyTime (originNorm Sid) encBits encBits :=
    (inCode_poly (originEnc Sid)).ite ComputableInPolyTime.id' (ComputableInPolyTime.const _)
  have htail : ComputableInPolyTime (fun x : UniformQuery =>
      writesNorm (P x.1) target (dropDelimited x.2.2)) encUniformQuery encBits := by
    refine (ComputableInPolyTime.filterWith valid hk
      (computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp hw))).of_enc_eq ?_
    intro x
    rfl
  have hs : ComputableInPolyTime (fun x : UniformQuery =>
      if x.2.1 then writesNorm (P x.1) target (dropDelimited x.2.2) else []) encUniformQuery encBits := by
    apply ComputableInPolyTime.finite_cases (tag := fun x : UniformQuery => x.2.1)
      (branch := fun c x => if c then writesNorm (P x.1) target (dropDelimited x.2.2) else []) hc
    intro c
    cases c
    · exact ComputableInPolyTime.const _
    · exact htail
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.delimit.comp (ho.comp (ComputableInPolyTime.undelimit.comp hw))) hs

/-- Decoding a program lends no wires, so the uniform lending clock requires
only the native public gate width. -/
theorem uniform_lendCard_of_width (P : ℕ → Params) (target : Sid)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (P k) Sid + GlobalLayout.answerBits (P k)) encUnary encUnary) :
    ComputableInPolyTime (fun x : UniformQuery =>
      (presentation P target).card x.1 ((words P target).decodeQuery x.1 x.2.1 x.2.2))
      encUniformQuery encUnary := by
  have hk : ComputableInPolyTime (Prod.fst : UniformQuery → ℕ) encUniformQuery encUnary :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun x : UniformQuery => x.2.1) encUniformQuery (encFinite Bool) :=
    (ComputableInPolyTime.fst (encFinite Bool) encBits).comp (ComputableInPolyTime.snd _ _)
  apply ComputableInPolyTime.finite_cases (tag := fun x : UniformQuery => x.2.1)
    (branch := fun c x => (presentation P target).card x.1
      ((words P target).decodeQuery x.1 c x.2.2)) hc
  intro c
  cases c
  · exact width.comp hk
  · exact ComputableInPolyTime.const 0

theorem uniformNormalization (P : ℕ → Params) (target : Sid)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      inCode (entryEnc (P x.1) target) x.2) (encProd encUnary encBits) encBool) :
    (deployment P target).port.words.UniformNormalization :=
  ⟨uniform_requestNorm_of_entryValidation P target valid,
    replyNorm_poly.comp (ComputableInPolyTime.snd _ _)⟩

theorem hasLendCard {n : ℕ} (P : ℕ → Params) (target : Sid)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (P k) Sid + GlobalLayout.answerBits (P k)) encUnary encUnary) :
    DepLift.HasLendCard n (deployment P target).port.words (deployment P target).port.card := by
  have hk : ComputableInPolyTime (fun x : PPTParam n => x.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact (uniform_lendCard_of_width P target width).comp
    ((hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

end QromOT.BatchOT.Global.CertifiedSetupWords
