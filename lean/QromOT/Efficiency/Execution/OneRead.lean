import QromOT.Efficiency.Execution.AuxLink
import QromOT.Efficiency.Execution.TapeReader
import CslibFrontier.Crypto.Computational.QuantumSampleElimination
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ParallelBase
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts

/-! # A single challenge prefix for a closed, advised reader

The suffix operates entirely on the device. Its classical input contains
the challenge word, but its initial density operator cannot depend on that
word. Reading the word leaves all advice wires untouched.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrefix
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime

abbrev Body := DepQEnvironmentOn (fun _ (_ : Empty) => Empty) (fun _ => OracleSpec.empty)
abbrev closedWords := DepWordInterface.const WordInterface.empty
abbrev emptyLend (_ : ℕ) (q : Empty) : Empty ≃ Fin 0 := q.elim

variable {I : Type} {Y : ℕ → Type} {V α : Type}
    (q : I) (port : DepWordInterface (fun k (_ : I) => Y k))

abbrev DeviceOnly (V : Type) := QPorts V (fun _ : Empty => Empty) OracleSpec.empty
abbrev ReadPorts (V I Y : Type) := QPorts V (fun _ : I => Empty) (fun _ => Y)

def attach {D : Type} (f : D → ProbOracleComp (DeviceOnly V) α) :
    ProbOracleComp (ReadPorts V I D) α := do
  let y ← ProbOracleComp.query (spec := ReadPorts V I D)
    (.inr ⟨q,Function.Embedding.ofIsEmpty⟩)
  ProbOracleComp.simulate (deviceAt (Function.Embedding.refl V)) (f y)

theorem erase_attach {D : Type} (f : D → ProbOracleComp (DeviceOnly V) α) (y : D) :
    eraseRead y (attach q f) = f y := by
  rw [eraseRead,attach,ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    answerRead,pure_bind,ProbOracleComp.simulate_simulate]
  have hh : (fun i => ProbOracleComp.simulate (answerRead (ι := I) y)
      (deviceAt (Function.Embedding.refl V) i)) =
      (fun i => ProbOracleComp.query (spec := DeviceOnly V) i) := by
    funext i
    rcases i with op | ⟨⟨⟩,_⟩
    rw [deviceAt,ProbOracleComp.simulate_query,answerRead]
    cases op
    rfl
  rw [hh,ProbOracleComp.simulate_query_self]

theorem attach_elementary {D : Type} (f : D → ProbOracleComp (DeviceOnly V) α)
    (h : ∀ y, OracleComp.QueriesSatisfy IsElementaryReq (f y)) :
    OracleComp.QueriesSatisfy IsElementaryReq (attach q f) := by
  apply OracleComp.QueriesSatisfy.liftBind_iff.mpr
  exact ⟨trivial,fun y => elementary_deviceAt _ _ (h y)⟩

theorem one_read {D : Type} (f : D → ProbOracleComp (DeviceOnly V) α) :
    OracleComp.IsCostBounded (portCost (fun _ : I => 1)) (attach q f) 1 := by
  have h : OracleComp.IsCostBounded (portCost (fun _ : I => 1))
      (ProbOracleComp.query (spec := ReadPorts V I D)
        (.inr ⟨q,Function.Embedding.ofIsEmpty⟩)) 1 := OracleComp.IsCostBounded.query _
  refine h.bind (m := 0) fun y => ?_
  generalize f y = p
  induction p using OracleComp.induction with
  | pure a => rw [ProbOracleComp.simulate_pure]; exact .pure _ _
  | query_bind i k ih =>
    rcases i with j | (op | ⟨⟨⟩,_⟩)
    · change OracleComp.IsCostBounded _ (ProbOracleComp.simulate _
        (ProbOracleComp.sample (ProbComp.unifFin j) >>= k)) _
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample]
      exact (OracleComp.IsCostBounded.query _).bind (m := 0) ih
    · change OracleComp.IsCostBounded _ (ProbOracleComp.simulate _
        (ProbOracleComp.query (spec := DeviceOnly V) (.inl op) >>= k)) _
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,deviceAt]
      exact (OracleComp.IsCostBounded.query _).bind (m := 0) ih

def pack (x z : List Bool) : List Bool := encProd encBits encBits (x,z)

def reader (Z : Body) (k : ℕ) :
    QEnvironmentOn (fun _ (_ : I) => Empty) (fun _ => Y k) where
  Reg _ := Z.Reg k
  init _ z := Z.init k (pack [] z)
  prog _ z := attach q fun y => Z k (pack (port.reply k q y) z)

theorem reader_run (Z : Body) (k : ℕ) (z : List Bool) (y : Y k)
    (h : Z.init k (pack [] z) = Z.init k (pack (port.reply k q y) z)) :
    readOnlyTest (reader q port Z k) k z y =
      (ProbOracleComp.runWith (closedHandler (Z.Reg k)) (Z k (pack (port.reply k q y) z))
        (Z.init k (pack (port.reply k q y) z))).map Prod.fst := by
  rw [readOnlyTest_eq_runWith_eraseRead]
  simp only [reader,erase_attach,h]
  rfl

end QromOT.BatchOT.Global.CertifiedPrefix
