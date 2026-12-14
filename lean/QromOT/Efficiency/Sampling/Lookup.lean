import QromOT.Efficiency.Oracle.Gate.SenderRun

/-! # Holding the modulus and all coefficients as ordinary input words

An arbitrary list of query descriptors defines total replies on typed
addresses. This avoids a uniform construction of the irreducible polynomial
and a test for its validity within the distinguisher. Only the actual input
distribution has to represent a field.
-/

noncomputable section
namespace QromOT.BatchOT.CertifiedHash

open Cslib Global AuthenticatedLayout SessionRouting
open Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM
variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {s : X → ℕ} (code : ∀ p, S p ↪ BitString (s p))
  (C : ∀ p, Codecs (F p)) (sid : ∀ p, S p)

/-- One classical cell, using the same routing and total descriptor
interpreter as the clean quantum gate. -/
def lookup (p : X) (bank : List QueryData) : ForeignSeed.Bank (F p) (S p) :=
  fun q =>
    let r := (nativeRoute (code p) (C p) (sid p) (encodeAddress q.1 q.2)).2
    let w := queryEval (bank.getD r.1 ((0,0),([],[])), r.2)
    ForeignSeed.reshape (fun i => (C p i.1).reply.toFun (fun j => w.getD j.val false)) q

theorem encoded_lookup (p : X) (bank : List QueryData) (j : S p) (x : Key (F p)) :
    nativeReply code C sid (p,bank) (encodeAddress j x) =
      encodeAnswer (Sid := S p) x (lookup code C sid p bank (j,x)) := by
  funext i
  have h : (nativeRoute (code p) (C p) (sid p) (encodeAddress j x)).1 = true := by
    simp only [nativeRoute,decodeAddress_encode]
    split <;> rfl
  simp only [nativeReply,routedEval,routeWords,encodeWords,BitString.ofList_ofFn,h,
    ite_true,nativeEncode,decodeAddress_encode,List.getD_ofFn,lookup]

theorem lookup_seed (p : X) {k : Bool → ℕ} (t : DomainSeed (code p) (C p) k) :
    lookup code C sid p (nativeBank (code p) (C p) t) = splitSeedTable (code p) (C p) (sid p) t := by
  funext ⟨j,x⟩
  apply (encodeAnswer (Sid := S p) x).injective
  rw [← encoded_lookup,nativeReply_eq,← answer_native]
  simp only [read_unpack,Quantum.ProgrammableRO.State.answer,Quantum.CompressedOracle.typedTableAnswer,
    decodeAddress_encode,Quantum.ProgrammableRO.State.lookup,ProgrammableRO.empty,Option.getD_none]

private theorem unpack_at {P : Params} {Sid : Type} (g : ForeignSeed.Bank P Sid)
    (j : Sid) (t : FixedTables.Tables P)
    (h : ∀ x, g (j,x) = readTables (fun _ : Sid => t) (j,x)) :
    unpack g j = t := by
  have he := funext h
  exact congrArg (fun f : (x : Key P) → Value x => unpack (fun q : Sid × Key P => f q.2) j) he

theorem lookup_seed_target (p : X) {k : Bool → ℕ} (t : DomainSeed (code p) (C p) k) :
    unpack (lookup code C sid p (nativeBank (code p) (C p) t)) (sid p) =
      targetTable (code p) (C p) t := by
  rw [lookup_seed]
  exact unpack_at _ _ _ (splitSeedTable_target _ _ _ _)

end QromOT.BatchOT.CertifiedHash
