import QromOT.Efficiency.Execution.OneRead

/-! # X4c: a hosted closed machine is a QPT word test

A reduction machine `M` that implements the imports of a fixed caller `Z` is hosted by
`Z.linkInput`: the linked environment boots `M` from the whole input word and runs the
caller on a polynomial projection of it. When the linked environment is an advised QPT
reader with no remaining ports, fixing its reply bound to zero gives one strict device
program on all words. Its stable law is the native closed run of `M` against the caller.

This is `HasPolyTimeView.exists_advised_closed_test` without the read-only challenge: the
input word itself is the program's input, so no word-program extension is needed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM

section Closed
variable {J : ℕ → Type} {L R : ∀ k, J k → Type} {O : ℕ → Type} [∀ k, Wires (O k)]
  {Z : DepQEnvironmentOn L R} {a : QuantumAdvice}
  {M : (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty)
    OracleSpec.empty (L k) (R k)}

theorem closed_test (boot : ∀ k, List Bool → ProbComp (M k ∅).State)
    (project : List Bool → List Bool)
    (h : (Z.linkInput M ∅ boot project).IsQPTWithAdvice closedWords emptyLend a) :
    ∃ T : ℕ → List Bool → Game, IsQPTWithAdvice a encBool T ∧
      ∀ k w, T k w = ({M k ∅ with init := boot k w} : QMachine _ _ _ _ _).run
        (Z k (project w)) (Z.init k (project w)) := by
  obtain ⟨own, hprog, helem, hadv⟩ := h
  -- the linked reader with reply bound zero, on the unary parameter and the input word
  let prog (k : ℕ) (w : List Bool) : FunctionOracleComp (DeviceOperation ⊕ Empty) Bool :=
    qLowerWith (closedWords.atParam k) (emptyLend k) (own k) 0
      ((Z.linkInput M ∅ boot project) k w)
  have hg : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    realize_ppt
  have hp : IsOraclePPT encBool prog := (hprog.preprocess hg).of_eq fun _ => rfl
  obtain ⟨p, hout⟩ := exists_advised_output hp
  obtain ⟨T, hT⟩ := hout a
  refine ⟨T, ⟨prog, p, hp, hT⟩, fun k w => ?_⟩
  obtain ⟨m, hm, hrun⟩ := (hadv k w).exists_closed_run _ (helem k w) (p.eval (k + w.length))
  rw [← hT k w m hm]
  exact hrun

end Closed
end QromOT.BatchOT.Grouped.Lattice.Certified
