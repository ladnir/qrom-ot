import QromOT.Efficiency.Sampling.Port

/-! # Assembling the private patch for a coherent evaluation -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedHash CertifiedPrefix CertifiedPartyUniform
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay CertifiedSetupWords
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  {F : ℕ → Params} {s : ℕ} (code : Sid ↪ BitString s) (C : ∀ k, Codecs (F k)) (sid : Sid)

open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)

def initialAnswer (k : ℕ) (w : List Bool) :=
  nativeReply (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => code) C
    (fun _ => sid) (k,bankInput w)

variable {code C sid} {X : Type} {enc : X ↪ List Bool}
  {k : X → ℕ} {st : X → List Bool}

theorem PublicWords.patch (u : PublicWords code C sid)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (ws : ∀ x, Writes (Value (P := F (k x))))
    (hw : ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (ws x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      (cacheCode (A (F (k x)) Sid) (B (F (k x)))).enc
        (deltaBatch (initialAnswer code C sid (k x) (st x)) sid (ws x))) enc encBits := by
  let base := fun x w => bankWords (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => code) C (fun _ => sid) ((k x,bankInput (st x)),w)
  have hf : ComputableInPolyTime (Function.uncurry base) (encProd enc encBits) encBits :=
    (bankWords_ppt (S := fun _ => Sid) (b := fun _ => s)
      (fun _ => code) C (fun _ => sid) u.route u.encode).comp
      (((hk.prod (bankInput_ppt.comp ht)).comp (fst enc encBits)).prod (snd _ _))
  refine (batchWord_ppt (s := fun _ => sid) (u.addr.comp hk) (u.ans.comp hk)
    (const _) hf hw).of_enc_eq ?_
  intro x
  exact congrArg encBits (batchWord_eq (P := F (k x)) sid sid (base x)
    (initialAnswer code C sid (k x) (st x)) (fun _ => rfl) (ws x)).symm

theorem PublicWords.inputs (u : PublicWords code C sid)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (cache : ∀ x, Cache (F (k x)) Sid)
    (hp : ComputableInPolyTime (fun x =>
      (cacheCode (A (F (k x)) Sid) (B (F (k x)))).enc (cache x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      (((k x,bankInput (st x)),CertifiedReplay.frame (cache x)),CertifiedReplay.frame
        (history (F (k x)) Sid (st x)))) enc (doubleEncoding encUnary) := by
  have h := frameWords_ppt.comp hp
  have hf := (frameFromState_ppt u.addr u.ans).comp (hk.prod ht)
  refine (((hk.prod (bankInput_ppt.comp ht)).prod h).prod hf).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,frameWords_cache,history]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
