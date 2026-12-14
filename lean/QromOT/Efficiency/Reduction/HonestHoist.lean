import QromOT.Efficiency.Reduction.HonestAdapter

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

/-- A classical preparation inside the first routed hash can move before its
deterministic routing gate. The continuation still sees the prepared state
and the reply of that hash. No condition on later adaptive actions is needed. -/
theorem hoistPreparation {ι S D α : Type} {spec : OracleSpec ι}
    (H : (q : ι) → StateT (S × D) PMF (spec q))
    (q0 q1 : ι) (r0 : spec q0) (f : D → D)
    (k : spec q1 → ProbOracleComp spec α)
    (cold : S) (μ : PMF S) (d : D)
    (enter : ∀ s, H q0 (s,d) = PMF.pure (r0,s,f d))
    (activate : H q1 (cold,f d) = μ.bind fun s => H q1 (s,f d)) :
    let p := do
      let _ ← ProbOracleComp.query (spec := spec) q0
      let a ← ProbOracleComp.query (spec := spec) q1
      k a
    ProbOracleComp.runWith H p (cold,d) =
      μ.bind fun warm => ProbOracleComp.runWith H p (warm,d) := by
  intro p
  have h (s : S) : ProbOracleComp.runWith H p (s,d) =
      (H q1 (s,f d)).bind (fun (a,s') => ProbOracleComp.runWith H (k a) s') := by
    subst p
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, enter, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [h, activate, PMF.bind_bind]

end QromOT.BatchOT.Global.CertifiedFixed
