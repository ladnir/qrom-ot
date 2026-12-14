import QromOT.Efficiency.Sampling.Delta

/-! # Uniform computation of replay corrections on untrusted write requests -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedNetworkPorts CertifiedPartyUniform
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedSetupWords
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid]

variable {X : Type} {enc : X ↪ List Bool}
  {a b : X → ℕ} {s : X → Sid} {base : X → List Bool → List Bool}
  {w : X → List Bool}

theorem correction_ppt
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hs : ComputableInPolyTime (fun x => word Session.wire (s x)) enc encBits)
    (hf : ComputableInPolyTime (Function.uncurry base) (encProd enc encBits) encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => correction (s x) (a x) (b x) (base x) (w x)) enc encBits := by
  have hu : ComputableInPolyTime (fun x => retarget (s x) (a x) (w x)) enc encBits := by
    unfold retarget
    fun_prop
  have h := hf.comp (id'.prod hu)
  unfold Function.uncurry Function.comp at h
  unfold correction
  apply bitsAppend hu
  exact bitsXorWithInput hb (by polytime)

theorem batchWord_ppt
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hs : ComputableInPolyTime (fun x => word Session.wire (s x)) enc encBits)
    (hf : ComputableInPolyTime (Function.uncurry base) (encProd enc encBits) encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => batchWord (s x) (a x) (b x) (base x) (w x)) enc encBits := by
  refine flatMapToBitsWithInput (f := fun x r =>
    Encoding.delimit (correction (s x) (a x) (b x) (base x) r))
    (computableInPolyTime_frames.comp hw) ?_
  refine ComputableInPolyTime.delimit.comp (correction_ppt (enc := encProd enc encBits) (w := Prod.snd)
    (base := fun y : X × List Bool => base y.1) (s := fun y => s y.1)
    (ha.comp (fst enc encBits)) (hb.comp (fst enc encBits)) (hs.comp (fst enc encBits)) ?_ (snd _ _))
  exact hf.comp (((fst enc encBits).comp (fst (encProd enc encBits) encBits)).prod (snd _ _))

theorem batch_decode_ppt {F : X → Params} {target : Sid}
    (ha : ComputableInPolyTime (fun x => A (F x) Sid) enc encUnary)
    (hb : ComputableInPolyTime (fun x => B (F x)) enc encUnary)
    (hs : ComputableInPolyTime (fun x => word Session.wire (s x)) enc encBits)
    (hf : ComputableInPolyTime (Function.uncurry base) (encProd enc encBits) encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime (fun y : X × List Bool =>
      inCode (entryEnc (F y.1) target) y.2) (encProd enc encBits) encBool)
    (f : ∀ x, Word (A (F x) Sid) → Word (B (F x)))
    (he : ∀ x (k : Key (F x)), BitString.ofList (B (F x))
      (base x (List.ofFn (encodeAddress (s x) k))) = f x (encodeAddress (s x) k)) :
    ComputableInPolyTime (fun x =>
      (cacheCode (A (F x) Sid) (B (F x))).enc
        (deltaBatch (f x) (s x) (writesDecode (F x) target (w x)))) enc encBits := by
  have hn : ComputableInPolyTime (fun x => writesNorm (F x) target (w x)) enc encBits := by
    exact (filterWith hv id' (computableInPolyTime_frames.comp hw)).of_enc_eq fun _ => rfl
  refine (batchWord_ppt ha hb hs hf hn).of_enc_eq ?_
  intro x
  rw [writesNorm_eq, batchWord_eq target (s x) (base x) (f x) (he x)]

end QromOT.BatchOT.Global.CertifiedFixed
