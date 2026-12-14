module

public import QromOT.Security.OracleSimulation.KeyGhost
public import QromOT.Security.OracleSimulation.OutputPads
public import QromOT.Security.Sender.Prog.Step1

/-!
# The active reduction's classical decision and output reads

The binding oracle supplies one digest. Three public inputs to the main oracle fix the check
labels, then the receiver needs one bit per check. Each output requires just its selected hash.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender Cslib Cslib.Crypto.Protocols.UC
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params}

/-- Compute the acceptance result and retain the digest needed in the reduction's history. -/
noncomputable def readKeyDecision {W : Type} (dflt : P.Table) (c : RecvCoins P)
    (h : P.Flight2) (f : P.Flight4) :
    ProbOracleComp (ROPorts P W) (BitVec P.wb × Option (P.Row → P.L)) := do
  let y ← readBind f.1
  let lab ← readEval dflt (flight4Reads c) (flight4Reads₂ c f)
    (fun T => Receiver.onFlight4 T (fun _ => y) c (some h) (some f))
  return (y, lab)

/-- Reads produce exactly the value consumed in the honest branch, even for a rejected flight. -/
theorem runFrom_readKeyDecision {W ι : Type} {I : ι → Type} {M : Machine I (ROPorts P W)}
    {T : P.Table} {Hb : P.BindTable} {s : M.State} (hr : AnswersReads M T Hb s)
    (dflt : P.Table) (c : RecvCoins P) (e : Option P.Packet) (h : P.Flight2) (f : P.Flight4) :
    M.runFrom (readKeyDecision dflt c h f) s =
      pure ((Hb f.1, honestState T c false e (some h) (some f) (Hb f.1)), s) := by
  simp only [readKeyDecision, Machine.runFrom_bind, runFrom_readBind hr, pure_bind,
    runFrom_readEval hr _ _ _ _ (fun _ h₁ => flight4Reads₂_congr _ _ h₁)
      (fun _ h₁ h₂ => (onFlight4_congr _ Hb _ _ h₁ h₂).trans
        (onFlight4_congr c Hb h f (fun _ _ => rfl) (fun _ _ => rfl)).symm),
    Machine.runFrom_pure, Sender.Prog.honestState_false_eq]
  rw [onFlight4_congr c Hb h f (fun _ _ => rfl) (fun _ _ => rfl)]

theorem readKeyDecision_isBounded {W : Type} (dflt : P.Table) (c : RecvCoins P)
    (h : P.Flight2) (f : P.Flight4) :
    IsQueryBounded (readKeyDecision (W := W) dflt c h f) (4 + Fintype.card P.Check) := by
  have h₁ : (flight4Reads c).card ≤ 3 := by
    unfold flight4Reads
    calc _ ≤ _ := Finset.card_insert_le _ _
         _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
         _ = _ := by simp
  have h₂ (t : P.Table) : (flight4Reads₂ c f t).card ≤ Fintype.card P.Check :=
    Finset.card_image_le.trans (by simp)
  unfold readKeyDecision
  have hh : IsQueryBounded (readBind (V := W) f.1) 1 := IsCostBounded.query _
  refine (hh.bind (m := 3 + Fintype.card P.Check) (fun y => ?_)).mono (by omega)
  exact ((readEval_isBounded _ _ _ _ _ h₂).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

end QromOT.BatchOTq.Compact
