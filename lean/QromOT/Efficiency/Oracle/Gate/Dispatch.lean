import QromOT.Efficiency.Oracle.Gate.Adaptive

/-! # Compiling a bounded-workspace activation -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

set_option backward.isDefEq.respectTransparency false
variable {a b s : ℕ} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- The input and output widths are fixed by the port. The amount of
temporary workspace may depend on the actual list of previous updates. -/
structure Plan (a b : ℕ) where
  work : ℕ
  gates : List GateCode

def Plan.impl (D : Plan a b) (f : (Fin a → Bool) → Fin b → Bool) (s : ℕ) :=
  D.work ≤ s ∧ CleanXor.Implements D.work D.gates f

def compile {A : Type} {enc : A ↪ List Bool} {u v : A → ℕ}
    {f : (i : A) → (Fin (u i) → Bool) → Fin (v i) → Bool}
    (D : CleanXor.Family enc u v f) (i : A) : Plan (u i) (v i) :=
  ⟨D.work i,D.gates i⟩

def Plan.issue {J : Type} {K R : J → Type} (D : Plan a b) (s : ℕ) :
    ProbOracleComp (QPorts (Fin s ⊕ Fin (a+b)) K R) Unit :=
  if h : D.work ≤ s then issueCodes (wires h) (phase D.gates) else pure ()

theorem Plan.elementary {J : Type} {K R : J → Type} (D : Plan a b) (s : ℕ) :
    OracleComp.QueriesSatisfy IsElementaryReq (D.issue (K := K) (R := R) s) := by
  unfold issue
  split
  · exact CertifiedGate.elementary _ _
  · exact .pure _

theorem Plan.run {D : Plan a b} {f : (Fin a → Bool) → Fin b → Bool}
    (h : D.impl f s) (e : Fin (a+b) ↪ W) (t : Device W Ref) {α : Type} (r : α) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Fin s))
      (ProbOracleComp.simulate (wireMap (resolve e))
        (D.issue s >>= fun _ => pure r)) (zeroExtend t s) =
    pure (r,zeroExtend (t.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate f))) s) := by
  erw [issue, dite_eq_left h.1, ProbOracleComp.simulate_bind,
    ProbOracleComp.runWith_bind, run_lent h.2 h.1 e t, PMF.pure_bind,
    ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure]
  rfl

variable {I : Type} {L E : I → Type}

theorem call_pure {O : Type} [Wires O] (M : Closed O L E)
    (i : I) (e : L i ↪ W) (x y : M.State) (r : E i) (ρ : Device (W ⊕ O) Ref)
    (h : (M.handle i).run x = pure (r,y)) :
    M.closedCall W Ref (.inr ⟨i,e⟩) (x,ρ) = PMF.pure (r,y,ρ) := by
  erw [QMachine.closedCall_inr, h, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_pure, PMF.pure_map]

theorem pad_pure (M : Closed Empty L E) (N : Closed (Fin s) L E)
    (store : M.State → N.State) (i : I) (e : L i ↪ W) (x y : M.State) (r : E i)
    (ρ : Device W Ref) (h : (M.handle i).run x = pure (r,y))
    (h' : (N.handle i).run (store x) = pure (r,store y)) :
    N.closedCall W Ref (.inr ⟨i,e⟩) (pad store s (x,ρ)) =
      (M.closedCall W Ref (.inr ⟨i,e⟩) (x,ρ)).map (Prod.map id (pad store s)) := by
  erw [call_pure M _ e x y r ρ h,call_pure N _ e _ _ _ (zeroExtend ρ s) h',PMF.pure_map]
  rfl

end QromOT.BatchOT.Global.CertifiedGate
