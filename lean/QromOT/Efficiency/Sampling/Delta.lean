import QromOT.Efficiency.Sampling.CacheKit

/-! # Computing the encoded corrections for an authenticated foreign write

A decoded write carries the address of the target session. The global
resource replaces the session field with the authenticated caller's session.
The correction uses the original answer at that foreign address.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedNetworkPorts CertifiedPartyUniform
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedSetupWords
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid]

def retarget (s : Sid) (a : ℕ) (w : List Bool) : List Bool :=
  word Session.wire s ++ ((w.take a).drop (Session.wire (Sid := Sid)).width)

def correction (s : Sid) (a b : ℕ) (base : List Bool → List Bool) (w : List Bool) :=
  let u := retarget s a w
  u ++ BitString.listXor b [base u, w.drop a]

theorem retarget_addr (t s : Sid) (x : Key P) :
    retarget s (A P Sid) (List.ofFn (encodeAddress t x)) = List.ofFn (encodeAddress s x) := by
  unfold retarget
  rw [List.take_of_length_le (by simp)]
  let c := BitCode.taggedBy GlobalLayout.portIndex (fun h => BitCode.bits (h.inputBits P))
  have h (v : Σ h : HashPort, Word (h.inputBits P)) :
      word Session.wire s ++ (word (Session.wire.prod c) (t,v)).drop
        (Session.wire (Sid := Sid)).width = word (Session.wire.prod c) (s,v) := by
    rw [word_prod,word_prod]
    rw [← length_word (Session.wire (Sid := Sid)) t, List.drop_left]
  unfold encodeAddress GlobalLayout.encode
  apply h

theorem correction_entry (t s : Sid) (x : Key P) (v : Value x)
    (base : List Bool → List Bool) (f : Word (A P Sid) → Word (B P))
    (hf : ∀ x : Key P, BitString.ofList (B P) (base (List.ofFn (encodeAddress s x))) =
      f (encodeAddress s x)) :
    correction s (A P Sid) (B P) base (entryEnc P t ⟨x,v⟩) =
      word (entryCode (A P Sid) (B P)) (encodeAddress s x,
        f (encodeAddress s x) + encodeAnswer (Sid := Sid) x v) := by
  have he : entryEnc P t ⟨x,v⟩ = List.ofFn (encodeAddress t x) ++
      List.ofFn (encodeAnswer (Sid := Sid) x v) := List.ofFn_fin_append _ _
  have ht : retarget s (A P Sid) (entryEnc P t ⟨x,v⟩) = List.ofFn (encodeAddress s x) := by
    rw [he]
    unfold retarget
    rw [List.take_left' (by simp)]
    have h := retarget_addr t s x
    unfold retarget at h
    rw [List.take_of_length_le (by simp)] at h
    exact h
  unfold correction
  rw [ht, he, List.drop_left' (by simp), entryCode,word_prod]
  apply congrArg (List.ofFn (encodeAddress s x) ++ ·)
  apply BitString.ofList_injOn (B P) (BitString.length_listXor _ _) (by simp [word])
  rw [BitString.ofList_listXor_pair,hf,BitString.ofList_ofFn]
  exact (BitString.ofList_ofFn _).symm

def batchWord (s : Sid) (a b : ℕ) (base : List Bool → List Bool) (w : List Bool) :=
  (frames w).flatMap (fun x => Encoding.delimit (correction s a b base x))

theorem batchWord_eq (t s : Sid) (base : List Bool → List Bool)
    (f : Word (A P Sid) → Word (B P))
    (hf : ∀ x : Key P, BitString.ofList (B P) (base (List.ofFn (encodeAddress s x))) =
      f (encodeAddress s x)) (ws : Writes (Value (P := P))) :
    batchWord s (A P Sid) (B P) base (encList (entryEnc P t) ws) =
      (cacheCode (A P Sid) (B P)).enc (deltaBatch f s ws) := by
  simp only [batchWord,frames_encList,List.flatMap_map,cacheCode,deltaBatch]
  induction ws with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,v⟩ := e
    rw [List.flatMap_cons,List.map_cons,encList_cons,ih]
    exact congrArg (fun r => Encoding.delimit r ++ _) (correction_entry t s x v base f hf)

end QromOT.BatchOT.Global.CertifiedFixed
