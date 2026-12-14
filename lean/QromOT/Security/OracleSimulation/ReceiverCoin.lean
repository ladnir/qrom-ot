module

public import QromOT.Security.OracleSimulation.ReceiverPhase

/-! # Independence of the receiver simulator's unused opposite-tag table -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Receiver.Hidden
  QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {R : RowsPart P}

/-- Replace the private opposite-tag table while retaining every other state component. -/
def setOpposite (W : WTab P) (s : SimState P R) : SimState P R := {s with x := (W, s.x.2)}

private theorem simF5_setOpposite {V : Type} (W : WTab P) (s : SimState P R) (f5 : P.Flight5) :
    simF5 (V := V) (setOpposite W s) f5 =
      Prod.map id (setOpposite W) <$> simF5 s f5 := by
  simp only [simF5, map_bind]
  congr 1
  funext st
  split
  · simp only [setOpposite, map_bind]
    congr 1
    funext _
    congr 1
    funext _
    congr 1
    funext o
    split <;> rfl
  · rfl

private theorem simSend_setOpposite {V : Type} (W : WTab P) (s : SimState P R) (m : Flight P)
    (h : ∀ f1 ρ, s.phase = .wait3 f1 → m = .f3 ρ → False) :
    simSend (V := V) (setOpposite W s) m =
      Prod.map id (setOpposite W) <$> simSend s m := by
  obtain ⟨T,r,η,ξ,ζ,x,ph,out,Hb,hb,rOut⟩ := s
  cases ph <;> cases m <;> first
    | exact (h _ _ rfl rfl).elim
    | exact simF5_setOpposite _ _ _
    | rfl

/-- The network actually submits a third flight to a sender waiting for it. -/
def revealsOpposite : NetQ P → SimState P R → Prop
  | .deliver i, s => i = 0 ∧ ∃ f1 ρ, s.phase = .wait3 f1 ∧ s.rOut = some (.f3 ρ)
  | .inject i m, s => i ≠ 0 ∧ ∃ f1 ρ, s.phase = .wait3 f1 ∧ m = .f3 ρ
  | _, _ => False

/-- On each activation before or after the unique reveal, replacing the hidden table
commutes with the actual oracle program. This includes coherent queries, polls, withheld
messages, and every reply to the backdoor calls on flight five. -/
theorem simNet_setOpposite (W : WTab P) (s : SimState P R) (q : NetQ P)
    (hn : ¬ revealsOpposite q s) :
    simNet q (setOpposite W s) = Prod.map id (setOpposite W) <$> simNet q s := by
  cases q with
  | deliver i =>
    have hout : (setOpposite W s).rOut = s.rOut := rfl
    by_cases hi : i = 0
    · cases hm : s.rOut with
      | none => simp only [simNet, hout, hi, hm, ↓reduceIte]; rfl
      | some m =>
        have h : ∀ f1 ρ, s.phase = .wait3 f1 → m = .f3 ρ → False := fun f1 ρ hp he =>
          hn ⟨hi, f1, ρ, hp, hm.trans (congrArg some he)⟩
        simp only [simNet, hout, hi, hm, ↓reduceIte]
        erw [simSend_setOpposite W s m h, Functor.map_map, Functor.map_map]
        rfl
    · simp only [simNet, hi, ↓reduceIte]; rfl
  | inject i m =>
    by_cases hi : i = 0
    · simp only [simNet, hi, ↓reduceIte]; rfl
    · have h : ∀ f1 ρ, s.phase = .wait3 f1 → m = .f3 ρ → False := fun f1 ρ hp he =>
        hn ⟨hi, f1, ρ, hp, he⟩
      simp only [simNet, hi, ↓reduceIte]
      erw [simSend_setOpposite W {s with rOut := some m} m h, Functor.map_map, Functor.map_map]
      rfl
  | read i => rfl
  | ro c => cases c <;> simp only [simNet, map_bind] <;> rfl

end QromOT.BatchOTq.Compact
