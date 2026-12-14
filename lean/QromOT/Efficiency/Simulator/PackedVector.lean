import QromOT.Efficiency.Simulator.FlightWords
import CslibFrontier.Foundations.Data.List.RowMajor

/-! # Uniform packing of indexed simulator field operations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedNetworkPorts

theorem packed_vector {X : Type} {n : ℕ} (c : BitCode X) (v : Fin n → X) :
    word (c.pi n) v = ((List.finRange n).map (fun j => word c (v j))).flatten := by
  change List.ofFn (BitCode.unblock (fun j => c.enc (v j))) = _
  exact (List.flatMap_ofFn_prod (fun j : Fin n => c.enc (v j))).symm

/-- No product-space enumeration is involved: the implementation runs one
total word operation per index, then concatenates the fixed-width results. -/
theorem packed_vector_ppt {α : Type} {i : α ↪ List Bool} {n : α → ℕ} {X : α → Type}
    (c : (a : α) → BitCode (X a)) (v : (a : α) → Fin (n a) → X a)
    (hn : ComputableInPolyTime n i encUnary)
    (program : (α × ℕ) → List Bool)
    (hp : ComputableInPolyTime program (encProd i encUnary) encBits)
    (he : ∀ a (j : Fin (n a)), program (a,j.val) = word (c a) (v a j)) :
    ComputableInPolyTime (fun a => word ((c a).pi (n a)) (v a)) i encBits := by
  have h : ComputableInPolyTime (fun p : α × ℕ =>
      if h : p.2 < n p.1 then word (c p.1) (v p.1 ⟨p.2,h⟩) else [])
      (encProd i encUnary) encBits := by
    have htest : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < n p.1))
        (encProd i encUnary) encBool :=
      unary_lt' (snd _ _) (hn.comp (fst _ _))
    refine (htest.ite hp (const [])).of_enc_eq fun p => ?_
    rcases p with ⟨a,j⟩
    by_cases hlt : j < n a
    · simp [hlt,he a ⟨j,hlt⟩]
    · simp [hlt]
  refine (bitsFlatten (indexed_words_ppt (fun a j => word (c a) (v a j)) hn h)).of_enc_eq fun a => ?_
  exact congrArg encBits (packed_vector (c a) (v a))

end QromOT.BatchOT.Global.SimQPT
