import EchoOT.BatchOT.Global.OTBoth

/-! # Equality of arbitrary public mailbox executions, including coherent calls -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTBoth
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref O : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev PublicMachine (P : Params) (Sid O : Type) [Session Sid] :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty (ReceiverPublicCaller.Lends P Sid)
    (execSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) ⊕ₒ PublicSpec)

def mailbox (bank : Sid → FixedTables.Tables P) :
    (q : _) → StateT (Mail P × DeviceState (Wires.card W) Ref Unit) PMF (ReceiverPublicCaller.Input P Sid W q)
  | .inl op,(s,ρ) => (closedHandler W (.inl op) ρ).map fun (r,ρ') => (r,s,ρ')
  | .inr ⟨.inl (.inl _),_⟩,(s,ρ) => PMF.pure (none,s,ρ)
  | .inr ⟨.inl (.inr q),_⟩,(s,ρ) => PMF.pure ((mail q s).1,(mail q s).2,ρ)
  | .inr ⟨.inr .eval,e⟩,(s,ρ) => (closedHandler W
      (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) {tables := bank}))⟩) ρ).map fun (_,ρ') => ((),s,ρ')

variable (M : PublicMachine P Sid O) [Wires O]

def injectState (put : Mail P → M.State) (x : Mail P × DeviceState (Wires.card W) Ref Unit) :
    M.State × DeviceState (Wires.card (W ⊕ O)) Ref Unit := (put x.1,zeroExtend x.2 (Wires.card O))

omit [DecidableEq Sid] in
theorem fixed {α : Type} (bank : Sid → FixedTables.Tables P) (put : Mail P → M.State)
    (party : ∀ (i : Fin 2) x s, ((M.handle (.inl (.inl (i,x)))).run (put s)) = pure (none,put s))
    (net : ∀ q s, ((M.handle (.inl (.inr q))).run (put s)) = pure ((mail q s).1,put (mail q s).2))
    (gate : ∀ s, ((M.handle (.inr .eval)).run (put s)) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) {tables := bank}))
      pure ((),put s))) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (s : Mail P) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (mailbox bank) Y (s,ρ)).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall M W Ref) Y (injectState M put (s,ρ))).map Prod.fst := by
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (injectState M put) (fun _ => True) (by simp) _ Y _ trivial
  rintro (op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩) ⟨s,d⟩ _
  · simp only [mailbox,injectState,PMF.map_comp]
    erw [QMachine.closedCall_inl]
    have h := congrArg (PMF.map (fun v : QDevice W op × DeviceState (Wires.card (W ⊕ O)) Ref Unit =>
      (v.1,put s,v.2))) (ReceiverIndependentProgramming.closedHandler_scratch (O := O) op d)
    erw [PMF.map_comp] at h
    exact h
  · simp only [mailbox,PMF.pure_map]
    exact (ReceiverIdealExecution.closedParty M _ e (put s) _ _ _ (party i x s)).symm
  · simp only [mailbox,PMF.pure_map]
    exact (ReceiverIdealExecution.closedParty M _ e (put s) _ _ _ (net q s)).symm
  · let U := xorGate (answer (layout P Sid) {tables := bank})
    let op : QOp W := ⟨_,e,.unitary U⟩
    simp only [mailbox,injectState,PMF.map_comp]
    erw [ReceiverIdealExecution.closedGate M (.inr .eval) e (Function.Embedding.refl _) U (put s) () _ (gate s)]
    have h := congrArg (PMF.map (fun v : QDevice W op × DeviceState (Wires.card (W ⊕ O)) Ref Unit =>
      ((),put s,v.2))) (ReceiverIndependentProgramming.closedHandler_scratch (O := O) op d)
    erw [PMF.map_comp] at h
    exact h

end EchoOT.BatchOT.Global.OTBoth
