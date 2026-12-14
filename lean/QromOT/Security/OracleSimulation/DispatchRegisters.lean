module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.ActiveReduction
public import QromOT.Security.OracleSimulation.PassiveReduction
public import QromOT.Security.OracleSimulation.PassiveBudget

/-! # A shared register for the two compact key-game reductions -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.Dispatch

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {OA OB O ιA ιB : Type} {LA EA : ιA → Type} {LB EB : ιB → Type}

/-- Retain only the right public ports, with the full private register. -/
def onlyRight (A : Parallel.Closed O (Sum.elim LA LB) (EA ⊕ₒ EB)) : Parallel.Closed O LB EB where
  State := A.State
  init := A.init
  handle q := A.handle (.inr q)

theorem onlyRight_run [Wires O] (A : Parallel.Closed O (Sum.elim LA LB) (EA ⊕ₒ EB))
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (p : ProbOracleComp (QPorts W LB EB) α) (d : DeviceState (Wires.card W) Ref Unit) :
    (onlyRight A).run p d = A.run (ProbOracleComp.simulate (liftImports LA EA) p) d := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  apply congrArg (PMF.bind _)
  funext s
  have h := Machine.runFrom_simulate_left (A.host W) ((onlyRight A).host W) id
    (liftImports LA EA) (fun q => ProbOracleComp.query q) (fun q t => ?_) p s
  · erw [Prod.map_id, id_map, ProbOracleComp.simulate_query_self] at h
    erw [h]
    rfl
  · erw [Prod.map_id, id_map, ProbOracleComp.simulate_query_self]
    rcases q with op | ⟨q,w⟩ <;> exact (Machine.runFrom_query _ _ _).trans rfl

theorem onlyRight_congr {O' : Type} [Wires O] [Wires O']
    {A : Parallel.Closed O (Sum.elim LA LB) (EA ⊕ₒ EB)}
    {B : Parallel.Closed O' (Sum.elim LA LB) (EA ⊕ₒ EB)} (h : RunEq A B) :
    RunEq (onlyRight A) (onlyRight B) := by
  intro W Ref α _ _ _ p d
  exact (onlyRight_run A p d).trans ((h _ d).trans (onlyRight_run B p d).symm)

/-- A left component with no private qubits may be discarded when no call addresses its ports. -/
theorem onlyRight_empty [Wires OB] (A : Parallel.Closed Empty LA EA) (B : Parallel.Closed OB LB EB) :
    RunEq (onlyRight (Parallel.pair A B)) B := by
  apply runEq_of_place (M := onlyRight (Parallel.pair A B)) (N := B) (Equiv.emptySum Empty OB) Prod.snd
  · simp only [onlyRight, Parallel.pair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    simp
  · intro q s
    change _ <$> ProbOracleComp.simulate (wireMap _) ((fun x => (x.1,s.1,x.2)) <$>
      ProbOracleComp.simulate (wireMap (Parallel.rightWires Empty OB (LB q))) ((B.handle q).run s.2)) = _
    erw [ProbOracleComp.simulate_map, Functor.map_map, simulate_wireMap_wireMap]
    have he : (Parallel.rightWires Empty OB (LB q)).trans
        (Equiv.sumCongr (Equiv.emptySum Empty OB) (Equiv.refl (LB q))).toEmbedding = Function.Embedding.refl _ := by
      ext x
      cases x <;> rfl
    erw [he, simulate_wireMap_refl]
    exact id_map _

variable (P : Params) [Nonempty P.Table]

/-- The passive reduction uses the same three private registers as the active reduction.
Its selected oracle exposes only the second main register and the binding register. -/
noncomputable abbrev passiveOracle :=
  onlyRight (tripleCompressed P)

theorem passiveOracle_run :
    RunEq (passiveOracle P) (Parallel.pair (compressedMain P) (compressedBind P)) := by
  let B := Parallel.pair (compressedMain P) (compressedBind P)
  have hB : RunEq B B := fun _ _ => rfl
  intro W Ref α _ _ _ p d
  exact (onlyRight_congr (Parallel.congr (main_runEq P) hB) p d).trans
    (onlyRight_empty (tableMain P) B p d)

theorem passiveOracle_budget : (passiveOracle P).IsBounded 3 := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  exact ⟨.pure _ _, fun q s => QMachine.Parallel.right_bound q s.1 s.2 (hp.2 q s.2)⟩

end QromOT.BatchOTq.Compact.Dispatch
