module

public import QromOT.Security.OracleSimulation.Pair
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Run

/-! # Exposing either oracle beneath the two-slot simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} {O : Type}

/-- Keep the main backend inside the relay, with bind calls as imports. -/
noncomputable def withMain (A : MainOracle P O) :
    QMachine O (Port.Lend (X := P.Packet) (bits P.Packet) P.wb)
      (Port.Reply (fun _ => BitVec P.wb)) (RLend P) (RSpec P) where
  State := Slots P × A.State
  init := do
    let a ← A.init
    return (⟨none, none⟩, a)
  handle
    | .inl _ => fun s => pure (none, s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.deliver _)) => fun s => pure (.inr none, s)
    | .inr (.inr (.read i)) => fun s => pure (.inr (if i = 0 then s.1.sout else s.1.rout), s)
    | .inr (.inr (.inject i m)) => fun s =>
      pure (.inr none,
        (if i = 0 then { s.1 with sout := some m } else { s.1 with rout := some m }, s.2))
    | .inr (.inr (.ro .mainQuery)) => fun s => do
      let a ← ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _))
        ((A.handle (.query (fun _ => false))).run s.2)
      return (.inr none, s.1, a.2)
    | .inr (.inr (.ro .bindQuery)) => fun s => do
      let _ ← ProbOracleComp.query
        (spec := QPorts (O ⊕ Fin (bits P.Packet + P.wb))
          (Port.Lend (X := P.Packet) (bits P.Packet) P.wb) (Port.Reply (fun _ => BitVec P.wb)))
        (.inr ⟨.query (fun _ => false), Function.Embedding.inr⟩)
      return (.inr none, s)

/-- Keep the bind backend inside the relay, with main calls as imports. -/
noncomputable def withBind (A : BindOracle P O) :
    QMachine O (Port.Lend (X := P.Addr) (bits P.Addr) P.w)
      (Port.Reply P.Val) (RLend P) (RSpec P) where
  State := Slots P × A.State
  init := do
    let a ← A.init
    return (⟨none, none⟩, a)
  handle
    | .inl _ => fun s => pure (none, s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.deliver _)) => fun s => pure (.inr none, s)
    | .inr (.inr (.read i)) => fun s => pure (.inr (if i = 0 then s.1.sout else s.1.rout), s)
    | .inr (.inr (.inject i m)) => fun s =>
      pure (.inr none,
        (if i = 0 then { s.1 with sout := some m } else { s.1 with rout := some m }, s.2))
    | .inr (.inr (.ro .bindQuery)) => fun s => do
      let a ← ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _))
        ((A.handle (.query (fun _ => false))).run s.2)
      return (.inr none, s.1, a.2)
    | .inr (.inr (.ro .mainQuery)) => fun s => do
      let _ ← ProbOracleComp.query
        (spec := QPorts (O ⊕ Fin (bits P.Addr + P.w))
          (Port.Lend (X := P.Addr) (bits P.Addr) P.w) (Port.Reply P.Val))
        (.inr ⟨.query (fun _ => false), Function.Embedding.inr⟩)
      return (.inr none, s)


private abbrev outerWire {O I L : Type} (x : O ⊕ L) : (O ⊕ I) ⊕ L :=
  ((Equiv.sumAssoc L O I).trans (Equiv.sumComm _ _))
    (Sum.inl ((resolve (Function.Embedding.refl L)) x))

private abbrev innerWire {O I L : Type} (x : I ⊕ L) : (O ⊕ I) ⊕ L :=
  ((Equiv.sumAssoc L O I).trans (Equiv.sumComm _ _))
    (resolve (O := I) (Function.Embedding.inr.trans
      (resolve (O := O) (Function.Embedding.refl L))) x)

private theorem forwardWire {A B L : Type} (x : B ⊕ L) :
    (Equiv.sumCongr (Equiv.sumEmpty (A ⊕ B) Empty).symm (Equiv.refl L)) (innerWire x) =
      outerWire (I := Empty) ((Function.Embedding.sumMap Function.Embedding.inr
        (Function.Embedding.refl L)) x) := by cases x <;> rfl

private theorem reverseInnerWire {A B L : Type} (x : A ⊕ L) :
    (Equiv.sumCongr ((Equiv.sumComm B A).trans (Equiv.sumEmpty _ Empty).symm) (Equiv.refl L))
      (innerWire x) = outerWire (I := Empty) ((Function.Embedding.sumMap Function.Embedding.inl
        (Function.Embedding.refl L)) x) := by cases x <;> rfl

private theorem reverseOuterWire {A B L : Type} (x : B ⊕ L) :
    (Equiv.sumCongr ((Equiv.sumComm B A).trans (Equiv.sumEmpty _ Empty).symm) (Equiv.refl L))
      (outerWire x) = outerWire (I := Empty) ((Function.Embedding.sumMap Function.Embedding.inr
        (Function.Embedding.refl L)) x) := by cases x <;> rfl

variable (P) [Nonempty P.Table]

private theorem placed_gate {W β : Type} {k : ℕ} {v w : Fin k ↪ W} {U : Gate k}
    {cont : Unit → ProbOracleComp (QPorts W (fun _ : Empty => Empty) OracleSpec.empty) β}
    (eq : ∀ i, v i = w i) :
    (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, v, .unitary U⟩)) cont :
      ProbOracleComp (QPorts W (fun _ : Empty => Empty) OracleSpec.empty) β) =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont := by
  obtain rfl : v = w := Function.Embedding.ext eq
  rfl

/-- The protocol's main encoding instantiates the typed oracle theorem. -/
theorem main_runEq : RunEq (compressedMain P) (tableMain P) := by
  let := mainNonempty P
  let := mainDecEq P
  intro W Ref α _ _ _ Z ρ
  exact run_compressed_eq_table (decode P.Addr) (mainEnc P) Z ρ

omit [Nonempty P.Table] in
/-- The packet-hash encoding instantiates the typed oracle theorem. -/
theorem bind_runEq : RunEq (compressedBind P) (tableBind P) := by
  intro W Ref α _ _ _ Z ρ
  exact run_compressed_eq_table (decode P.Packet) (bindEnc P) Z ρ


/-- The main relay followed by its oracle gives the corresponding ideal world. -/
theorem main_table_table (κ : ℕ) :
    RunEq ((withMain (tableMain P)).comp (tableBind P))
      (idealWorld (simPair (tableMain P) (tableBind P)) κ Finset.univ) := by
  apply runEq_of_place (M := ((withMain (tableMain P)).comp (tableBind P)))
    (N := (idealWorld (simPair (tableMain P) (tableBind P)) κ Finset.univ))
    (Equiv.sumEmpty _ Empty).symm
    (fun s => ((s.1.1, s.1.2, s.2), {}))
  · change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
        (simPair (tableMain P) (tableBind P)).init >>= fun s => pure (s, sF)) :
          ProbComp _).eval = _
    simp only [withMain, simPair, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    apply PMF.bind_comm
  · intro q s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | ro c => cases c <;> rfl


/-- The main relay followed by its oracle gives the corresponding ideal world. -/
theorem main_table_compressed (κ : ℕ) :
    RunEq ((withMain (tableMain P)).comp (compressedBind P))
      (idealWorld (simPair (tableMain P) (compressedBind P)) κ Finset.univ) := by
  apply runEq_of_place (M := ((withMain (tableMain P)).comp (compressedBind P)))
    (N := (idealWorld (simPair (tableMain P) (compressedBind P)) κ Finset.univ))
    (Equiv.sumEmpty _ Empty).symm
    (fun s => ((s.1.1, s.1.2, s.2), {}))
  · change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
        (simPair (tableMain P) (compressedBind P)).init >>= fun s => pure (s, sF)) :
          ProbComp _).eval = _
    simp only [withMain, simPair, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    rfl
  · intro q s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | ro c =>
        cases c with
        | mainQuery => rfl
        | bindQuery =>
            apply placed_gate
            intro i
            exact forwardWire (queryActWires (X := P.Packet) (w := P.wb) (a := bits P.Packet) i)


/-- The bind relay followed by its oracle gives the corresponding ideal world. -/
theorem bind_table_compressed (κ : ℕ) :
    RunEq ((withBind (compressedBind P)).comp (tableMain P))
      (idealWorld (simPair (tableMain P) (compressedBind P)) κ Finset.univ) := by
  apply runEq_of_place (M := ((withBind (compressedBind P)).comp (tableMain P)))
    (N := (idealWorld (simPair (tableMain P) (compressedBind P)) κ Finset.univ))
    ((Equiv.sumComm _ _).trans (Equiv.sumEmpty _ Empty).symm)
    (fun s => ((s.1.1, s.2, s.1.2), {}))
  · change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
        (simPair (tableMain P) (compressedBind P)).init >>= fun s => pure (s, sF)) :
          ProbComp _).eval = _
    simp only [withBind, simPair, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    rfl
  · intro q s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | ro c =>
        cases c with
        | mainQuery => rfl
        | bindQuery =>
            apply placed_gate
            intro i
            exact reverseOuterWire
              (queryActWires (X := P.Packet) (w := P.wb) (a := bits P.Packet) i)


/-- The bind relay followed by its oracle gives the corresponding ideal world. -/
theorem bind_compressed_compressed (κ : ℕ) :
    RunEq ((withBind (compressedBind P)).comp (compressedMain P))
      (idealWorld (simPair (compressedMain P) (compressedBind P)) κ Finset.univ) := by
  apply runEq_of_place (M := ((withBind (compressedBind P)).comp (compressedMain P)))
    (N := (idealWorld (simPair (compressedMain P) (compressedBind P)) κ Finset.univ))
    ((Equiv.sumComm _ _).trans (Equiv.sumEmpty _ Empty).symm)
    (fun s => ((s.1.1, s.2, s.1.2), {}))
  · change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
        (simPair (compressedMain P) (compressedBind P)).init >>= fun s => pure (s, sF)) :
          ProbComp _).eval = _
    simp only [withBind, simPair, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
    rfl
  · intro q s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | ro c =>
        cases c with
        | mainQuery =>
            apply placed_gate
            intro i
            exact reverseInnerWire (queryActWires (X := P.Addr) (w := P.w) (a := bits P.Addr) i)
        | bindQuery =>
            apply placed_gate
            intro i
            exact reverseOuterWire
              (queryActWires (X := P.Packet) (w := P.wb) (a := bits P.Packet) i)

end QromOT.BatchOTq.Compact
