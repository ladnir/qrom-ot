import QromOT.Efficiency.Sampling.DeltaTime

/-! # A shared classical read of the programmable bank -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedHash
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay SessionRouting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} (code : ∀ p, S p ↪ BitString (b p)) (C : ∀ p, Codecs (F p)) (sid : ∀ p, S p)
  {enc : X ↪ List Bool}

def bankWords : (X × List QueryData) × List Bool → List Bool :=
  routedEval Prod.snd (fun u => routeWords code C sid (u.1.1, u.2))
    (fun u => encodeWords (Sid := S) C ((u.1.1.1, u.1.2), u.2))

theorem bankWords_ppt
    (hr : ComputableInPolyTime (routeWords code C sid) (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime (encodeWords (Sid := S) C)
      (encProd (encProd enc encBits) encBits) encBits) :
    ComputableInPolyTime (bankWords code C sid)
      (encProd (encodeWidthFamily enc) encBits) encBits := by
  have hpub : ComputableInPolyTime (fun p : X × List QueryData => p.1)
      (encodeWidthFamily enc) enc := fst enc (encList queryEncoding)
  have hin : ComputableInPolyTime (fun p : (X × List QueryData) × List Bool => (p.1.1, p.2))
      (encProd (encodeWidthFamily enc) encBits) (encProd enc encBits) :=
    (hpub.comp (fst _ encBits)).prod (snd _ encBits)
  exact polyTime_routedEval (snd _ _) (hr.comp hin)
    (he.comp ((hin.comp (fst _ encBits)).prod (snd _ encBits)))

theorem bankWords_native (p : X) (ds : List QueryData) (u : Word (A (F p) (S p))) :
    BitString.ofList (B (F p)) (bankWords code C sid ((p,ds),List.ofFn u)) =
      Programmable.answer (GlobalLayout.layout (F p) (S p))
        {tables := unpack (CertifiedHash.lookup code C sid p ds)} u := by
  rw [← answer_native,read_unpack]
  exact congrFun (native_lookup code C sid p ds) u

theorem bankWords_foreign (p : X) (ds : List QueryData) (j : S p)
    (t : S p → FixedTables.Tables (F p))
    (h : t j = unpack (CertifiedHash.lookup code C sid p ds) j) (x : Key (F p)) :
    BitString.ofList (B (F p)) (bankWords code C sid ((p,ds),List.ofFn (encodeAddress j x))) =
      Programmable.answer (GlobalLayout.layout (F p) (S p)) {tables := t} (encodeAddress j x) := by
  rw [bankWords_native,← answer_native,← answer_native]
  simp only [Quantum.ProgrammableRO.State.answer,CompressedOracle.typedTableAnswer,
    decodeAddress_encode,Quantum.ProgrammableRO.State.lookup,ProgrammableRO.empty,Option.getD_none]
  rcases x with ⟨p,x⟩
  cases p <;> simp only [readTables,h]

end QromOT.BatchOT.Global.CertifiedFixed
