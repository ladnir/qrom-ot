import QromOT.Efficiency.Simulator.Link.LowerEq

/-! # Putting equivalent honest activations below the adversary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedRealInner

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CertifiedSimLowerRun CertifiedSimLowerEq

variable {O OB ιI ιJ ιE : Type} {LI I : ιI → Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

/-- A physical activation equivalence is preserved when the modified machine
is called adaptively as an import of an unreplaced controller. -/
theorem comp_left (A : QMachine O LJ J LE E)
    (B : QMachine OB LI I LJ J) (h : Activation B) (hb : Equivalent B h) :
    Equivalent (A.comp B) (A.comp (patch B h)).handle := by
  intro q st τ handler hp t
  rw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, Machine.runWith_runFrom,
    Machine.runWith_runFrom]
  let e := Function.Embedding.refl ((O ⊕ OB) ⊕ LE q)
  have hs : stack ((patch B h).below O e) handler = stack (B.below O e) handler := by
    funext z s
    rcases z with op | ⟨j,f⟩
    · rw [stack_device _ _ (compWires.trans e) (fun op s => QMachine.below_handle_inl _ _ _ op s),
        stack_device _ _ (compWires.trans e) (fun op s => QMachine.below_handle_inl _ _ _ op s)]
    · change PMF.map _ (ProbOracleComp.runWith handler
          (ProbOracleComp.simulate (wireMap (innerWires e f)) ((h j).run s.1)) s.2) =
        PMF.map _ (ProbOracleComp.runWith handler
          (ProbOracleComp.simulate (wireMap (innerWires e f)) ((B.handle j).run s.1)) s.2)
      simp only [ProbOracleComp.runWith_simulate]
      congr 1
      exact hb j s.1 _ (relabel_physical _ _ (innerWires e f) (fun _ => rfl) hp) s.2
  change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (stack ((patch B h).below O e) handler)
    ((A.handle q).run st.1) (st.2,t))) =
    PMF.map _ (PMF.map _ (ProbOracleComp.runWith (stack (B.below O e) handler)
      ((A.handle q).run st.1) (st.2,t)))
  rw [hs]
  rfl

end QromOT.BatchOT.Global.CertifiedRealInner
