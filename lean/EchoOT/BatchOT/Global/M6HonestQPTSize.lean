import EchoOT.BatchOT.Global.M6HonestQPTState

/-! # Fixed-state-size invariant at the native word boundary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace EchoOT.BatchOT.Global.M6HonestQPTSize

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open EchoOT.BatchOTq M6HonestQPTState

variable {n : ℕ} {O ιI ιE : ℕ → Type} {LI I : (k : ℕ) → ιI k → Type}
  {LE E : (k : ℕ) → ιE k → Type}
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (LI k) (I k) (LE k) (E k)}
  {ci : ∀ k, ιI k → ℕ} {ce : ∀ k, ιE k → ℕ}

/-- Fixed-width memory proves zero additive growth for every supported
word activation, independent of reply contents and request length. -/
theorem preserve_fixed (iI : DepWordInterface I) (iE : DepWordInterface E)
    (li : ∀ k q, LI k q ≃ Fin (ci k q)) (le : ∀ k q, LE k q ≃ Fin (ce k q))
    (own : ∀ k, WirePos (O k)) (codec : DepQStateCodec M)
    (width : ℕ → Finset (Fin n) → ℕ)
    (hw : ∀ k C (s : (M k C).State), ((codec k C).enc s).length = width k C)
    (p : PPTParam n) (request : iE.Channel × List Bool) (s : (M p.secParam p.corrupted).State)
    (out : List Bool × List Bool)
    (h : out ∈ OracleComp.support (qWordHandleDep M iI iE li le own codec p request
      ((codec p.secParam p.corrupted).enc s))) :
    out.2.length = ((codec p.secParam p.corrupted).enc s).length := by
  unfold qWordHandleDep qWordHandle at h
  rw [OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨⟨r,s'⟩,_,rfl⟩ := h
  exact (hw _ _ s').trans (hw _ _ s).symm

end EchoOT.BatchOT.Global.M6HonestQPTSize
