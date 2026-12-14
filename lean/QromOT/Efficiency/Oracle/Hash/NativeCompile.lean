import QromOT.Efficiency.Oracle.Hash.Native

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global Global.AuthenticatedLayout SessionRouting
open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {P : A → Params} {Sid : A → Type}
  [∀ p, Session (Sid p)] [∀ p, DecidableEq (Sid p)]

abbrev InputWidth (P : A → Params) (Sid : A → Type) [∀ p, Session (Sid p)]
    (p : A × List QueryData) := GlobalLayout.addressBits (P p.1) (Sid p.1)

abbrev OutputWidth (P : A → Params) (p : A × List QueryData) :=
  GlobalLayout.answerBits (P p.1)

def encodeWidthFamily (enc : A ↪ List Bool) : (A × List QueryData) ↪ List Bool :=
  encProd enc (encList queryEncoding)

/-- The structural word computations are the actual raw decoder and native reply
encoder. These functions carry only public codec information. -/
noncomputable def routeWords {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A × List Bool) : Route :=
  nativeRoute (sid p.1) (C p.1) (target p.1) (BitString.ofList _ p.2)

def encodeWords (C : ∀ p, Codecs (P p)) (p : (A × List Bool) × List Bool) : List Bool :=
  nativeEncode (Sid := Sid p.1.1) (C p.1.1) (BitString.ofList _ p.1.2) p.2

noncomputable def nativeReply {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p)
    (p : A × List QueryData) (x : BitString (InputWidth P Sid p)) :
    BitString (OutputWidth P p) :=
  fun j => (routedEval Prod.snd (fun u => routeWords sid C target (u.1.1, u.2))
    (fun u => encodeWords (Sid := Sid) C ((u.1.1.1, u.1.2), u.2))
    (p, List.ofFn x)).getD j.val false

/-- The seed bank is explicit circuit-generator input. The only machine assumptions
concern widths, structural address routing, and structural reply encoding. -/
theorem exists_nativeQuery {enc : A ↪ List Bool} {s : A → ℕ}
    (sid : ∀ p, Sid p ↪ BitString (s p)) (C : ∀ p, Codecs (P p))
    (target : ∀ p, Sid p)
    (ha : ComputableInPolyTime (fun p => GlobalLayout.addressBits (P p) (Sid p)) enc encUnary)
    (hb : ComputableInPolyTime (fun p => GlobalLayout.answerBits (P p)) enc encUnary)
    (hr : ComputableInPolyTime (routeWords sid C target) (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime (encodeWords (Sid := Sid) C)
      (encProd (encProd enc encBits) encBits) encBits) :
    Nonempty (Quantum.CleanXor.Family (encodeWidthFamily enc) (InputWidth P Sid)
      (OutputWidth P) (nativeReply sid C target)) := by
  have hpub : ComputableInPolyTime (fun p : A × List QueryData => p.1)
      (encodeWidthFamily enc) enc := fst enc (encList queryEncoding)
  have hin : ComputableInPolyTime (fun p : (A × List QueryData) × List Bool => (p.1.1, p.2))
      (encProd (encodeWidthFamily enc) encBits) (encProd enc encBits) :=
    (hpub.comp (fst _ encBits)).prod (snd _ encBits)
  exact exists_routedQuery (ha.comp hpub) (hb.comp hpub) (snd _ _)
    (hr.comp hin) (he.comp ((hin.comp (fst _ encBits)).prod (snd _ encBits)))

/-- For the instantiated seed bank the same compiler implements the native
target/foreign table, including zero on malformed addresses. -/
theorem nativeReply_eq {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (x : Word (GlobalLayout.addressBits (P p) (Sid p))) :
    nativeReply sid C target (p, nativeBank (sid p) (C p) seeds) x =
      Programmable.answer (GlobalLayout.layout (P p) (Sid p))
        {tables := unpack (splitSeedTable (sid p) (C p) (target p) seeds)} x :=
  native_dispatch_eq (sid p) (C p) (target p) seeds x

end QromOT.BatchOT.CertifiedHash
