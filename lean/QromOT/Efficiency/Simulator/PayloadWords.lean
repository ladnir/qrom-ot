import QromOT.Efficiency.Simulator.PackedVector
import QromOT.Efficiency.Simulator.HonestState

/-! # Packed corrupt-receiver choice and payload vectors from field words -/

noncomputable section
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq Receiver.Sim Receiver.HiddenSpike CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTField

variable {α : Type} {i : α ↪ List Bool} {F : ℕ → Params} {D : ∀ k, Fields (F k)}
  (A : Algebra F D) (k : α → ℕ)

/-- A total encoded field lookup, with its law on in-range component indices. -/
structure IndexedField {X : α → Type} (n : α → ℕ) (c : (a : α) → BitCode (X a))
    (field : (a : α) → Fin (n a) → X a) where
  run : α × ℕ → List Bool
  ppt : ComputableInPolyTime run (encProd i encUnary) encBits
  exact : ∀ a (j : Fin (n a)), run (a,j.val) = word (c a) (field a j)

variable (r : (a : α) → (F (k a)).Row → (F (k a)).L) (f5 : (a : α) → (F (k a)).Flight5)
  (hk : ComputableInPolyTime k i encUnary)
  (hn : ComputableInPolyTime (fun a => (F (k a)).n) i encUnary)
  (lab : IndexedField (i := i) (fun a => (F (k a)).n) (fun a => (F (k a)).labCode)
    (fun a j => yj (r a) (f5 a) j))
  (corr : IndexedField (i := i) (fun a => (F (k a)).n) (fun _ => zmod2Code)
    (fun a j => (f5 a).2 j))

include A hk hn lab corr in
theorem chosen_vector_ppt :
    ComputableInPolyTime (fun a => word (choice (F (k a))) (chosen (r a) (f5 a))) i encBits := by
  apply packed_vector_ppt (fun _ => zmod2Code) (fun a => chosen (r a) (f5 a)) hn
    (fun q => chosenWord A (k q.1) (lab.run q) (corr.run q))
  · exact chosenWord_ppt A (hk.comp (fst i encUnary)) lab.ppt corr.ppt
  · intro a j
    rw [lab.exact,corr.exact,chosenWord_exact]

variable (ζ : (a : α) → (F (k a)).OutSalt) (T : (a : α) → (F (k a)).Table)
  (o : (a : α) → Fin (F (k a)).n → (F (k a)).M) (v : (a : α) → (F (k a)).Output)
  (value : IndexedField (i := i) (fun a => (F (k a)).n) (fun a => (D (k a)).message) (fun a j => v a j))
  (pad : IndexedField (i := i) (fun a => (F (k a)).n) (fun a => (D (k a)).message)
    (fun a j => (T a).out (ζ a) j ((F (k a)).π (yj (r a) (f5 a) j)) (yj (r a) (f5 a) j)))
  (other : IndexedField (i := i) (fun a => (F (k a)).n) (fun a => (D (k a)).message) (fun a j => o a j))

include A hk hn lab corr value pad other in
theorem payload_vector_ppt :
    ComputableInPolyTime
      (fun a => word (pairs (F (k a)) (D (k a))) (simF6 (r a) (ζ a) (T a) (f5 a) (o a) (v a))) i encBits := by
  apply packed_vector_ppt (fun a => both (D (k a)).message)
    (fun a => simF6 (r a) (ζ a) (T a) (f5 a) (o a) (v a)) hn
    (fun q => payloadPair A (k q.1) (lab.run q) (corr.run q) (value.run q) (pad.run q) (other.run q))
  · exact payloadPair_ppt A (hk.comp (fst i encUnary)) lab.ppt corr.ppt value.ppt pad.ppt other.ppt
  · intro a j
    rw [lab.exact,corr.exact,value.exact,pad.exact,other.exact,payloadPair_exact]

include A in
/-- The tag rows use the same check enumeration as the private state codec. -/
theorem tag_vector_ppt
    (η : (a : α) → (F (k a)).Salt) (T : (a : α) → (F (k a)).Table)
    (seed : (a : α) → (F (k a)).Seed) (o : (a : α) → (F (k a)).Check → ZMod 2)
    (hk : ComputableInPolyTime k i encUnary)
    (hc : ComputableInPolyTime (fun a => Fintype.card (F (k a)).Check) i encUnary)
    (x : IndexedField (i := i) (fun a => Fintype.card (F (k a)).Check) (fun a => (F (k a)).labCode)
      (fun a j => xj (r a) (T a) (seed a) ((D (k a)).checks.symm j)))
    (known : IndexedField (i := i) (fun a => Fintype.card (F (k a)).Check) (fun _ => zmod2Code)
      (fun a j =>
        let j' := (D (k a)).checks.symm j
        let label := xj (r a) (T a) (seed a) j'
        (T a).bit (η a) (seed a) j' ((F (k a)).π label) label))
    (other : IndexedField (i := i) (fun a => Fintype.card (F (k a)).Check) (fun _ => zmod2Code)
      (fun a j => o a ((D (k a)).checks.symm j))) :
    ComputableInPolyTime (fun a => word (checks (F (k a)) (D (k a)) (both zmod2Code))
      (tagsO (r a) (η a) (T a) (o a) (seed a))) i encBits := by
  apply packed_vector_ppt (fun _ => both zmod2Code)
    (fun a j => tagsO (r a) (η a) (T a) (o a) (seed a) ((D (k a)).checks.symm j)) hc
    (fun q => pairWithKnown (A.parity.run (k q.1,x.run q)) (known.run q) (other.run q))
  · exact pairWithKnown_ppt (A.parity.lift (hk.comp (fst i encUnary)) x.ppt) known.ppt other.ppt
  · intro a j
    rw [x.exact,known.exact,other.exact,tagsWord_exact]

end QromOT.BatchOT.Global.SimQPT
