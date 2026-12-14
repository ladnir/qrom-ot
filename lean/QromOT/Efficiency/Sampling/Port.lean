import QromOT.Efficiency.Sampling.Program
import QromOT.Efficiency.Sampling.SenderBody

/-! # Public port calculations for the two tests -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedHash CertifiedPrefix CertifiedPartyUniform
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay CertifiedSetupWords
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  {F : ℕ → Params} {s : ℕ} (code : Sid ↪ BitString s) (C : ∀ k, Codecs (F k)) (sid : Sid)

/-- Public encoding algorithms shared by every transition of both tests. -/
structure PublicWords : Prop where
  addr : ComputableInPolyTime (fun k => A (F k) Sid) encUnary encUnary
  ans : ComputableInPolyTime (fun k => B (F k)) encUnary encUnary
  route : ComputableInPolyTime (routeWords (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => code) C (fun _ => sid)) (encProd encUnary encBits) routeEncoding
  encode : ComputableInPolyTime (encodeWords (Sid := fun _ => Sid) C)
    (encProd (encProd encUnary encBits) encBits) encBits
  valid : ComputableInPolyTime (fun y : SizedWord =>
    inCode (entryEnc (F y.1) sid) y.2) encSizedWord encBool

variable {code C sid} {X : Type} {enc : X ↪ List Bool}
  {k : X → ℕ} {st msg : X → List Bool}

def history (P : Params) (Sid : Type) [Session Sid] (w : List Bool) : Cache P Sid :=
  (cacheCode (A P Sid) (B P)).decode (Encoding.dropDelimited (payload w))

def portResult {P : Params} (target : Sid) (t : Sid → FixedTables.Tables P)
    (w m : List Bool) : Bool × List Bool :=
  let raw := Programmable.answer (GlobalLayout.layout P Sid) {tables := t}
  let z := directProgram target raw (originDecode Sid (Encoding.undelimit m))
    (writesDecode P target (Encoding.dropDelimited m)) (history P Sid w)
  (z.1,(cacheCode (A P Sid) (B P)).enc z.2)

theorem PublicWords.program (u : PublicWords code C sid)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)
    (tables : ∀ x, Sid → FixedTables.Tables (F (k x)))
    (h : ∀ x j, j ≠ sid → tables x j = unpack (CertifiedHash.lookup
      (S := fun _ => Sid) (s := fun _ => s) (fun _ => code) C
      (fun _ => sid) (k x) (bankInput (st x))) j) :
    ComputableInPolyTime (fun x => portResult sid (tables x) (st x) (msg x))
      enc (encProd encBool encBits) := by
  let base := fun x w => bankWords (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => code) C (fun _ => sid) ((k x,bankInput (st x)),w)
  refine directProgram_ppt (F := fun x => F (k x)) sid
    (fun x => Programmable.answer (GlobalLayout.layout (F (k x)) Sid) {tables := tables x})
    base (fun x => history (F (k x)) Sid (st x)) msg (u.addr.comp hk) (u.ans.comp hk) ?_ hm ?_ ?_ ?_
  · exact (bankWords_ppt (S := fun _ => Sid) (b := fun _ => s)
      (fun _ => code) C (fun _ => sid) u.route u.encode).comp
      (((hk.prod (bankInput_ppt.comp ht)).comp (fst enc encBits)).prod (snd _ _))
  · exact u.valid.comp (g := fun y : X × List Bool => (k y.1,y.2)) ((hk.comp (fst enc encBits)).prod (snd _ _))
  · exact (cache_normalize u.addr u.ans).comp
      (g := fun x => (k x,Encoding.dropDelimited (payload (st x))))
      (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp ht)))
  · intro j hj x e
    exact bankWords_foreign (S := fun _ => Sid) (b := fun _ => s)
      (fun _ => code) C (fun _ => sid) (k x) (bankInput (st x)) j (tables x) (h x j hj) e

end QromOT.BatchOT.Global.CertifiedFixed
