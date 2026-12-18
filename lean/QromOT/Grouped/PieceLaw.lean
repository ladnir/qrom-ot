import QromOT.Grouped.Terminal

/-! # A filtered summand depends only on transcripts that can still contribute -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 300000
variable {P : Params} {S : Shape P}

variable {Sid W Ref X Ω : Type} [DecidableEq Sid] [DecidableEq Ω]
  (E : S.Encoding Sid) (sid : Sid)
  (v w : X → S.Table) (a b : Action S X)
  (key : X → Ω) (j : Ω) (active : X → Prop)
  (accept : ∀ x, key x = j → active x)
  (back : ∀ i x, active (a i x).2 → active x)
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) (ρ : Device W Ref)

include accept back in
theorem inactive (hx : ¬active x) :
    E.piece sid v a Y x g ρ key j = PMF.pure false := by
  change observe (closedHandler W) (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ = _
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure y =>
    have h : key x ≠ j := fun e => hx (accept _ e)
    change observe (closedHandler W) (pure (if key x = j then y else false)) ρ = _
    simp [observe,h]
  | query_bind q next ih =>
    change observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ = _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal]
    · rw [obs_draw]
      exact (congrArg _ (funext fun r => ih r x g ρ hx)).trans (PMF.bind_const ..)
    · rw [obs_step]
      refine Eq.trans ?_ (PMF.bind_const (closedHandler W (.inl op) ρ) _)
      exact congrArg _ (funext fun r => ih r.1 x g r.2 hx)
    · exact ih _ _ _ _ (fun ha => hx (back i x ha))
    · rw [obs_step]
      refine Eq.trans ?_ (PMF.bind_const (closedHandler W (.inl (E.gate sid W e (v x) g)) ρ) _)
      exact congrArg _ (funext fun r => ih () x g r.2 hx)
    · exact ih _ _ _ _ hx

include accept back in
theorem piece_congr (tables : ∀ x, active x → v x = w x)
    (state : ∀ i x, (a i x).2 = (b i x).2)
    (reply : ∀ i x, active (a i x).2 → (a i x).1 = (b i x).1) :
    E.piece sid v a Y x g ρ key j = E.piece sid w b Y x g ρ key j := by
  have back' (i x) (h : active (b i x).2) : active x := back i x (by rw [state]; exact h)
  change observe (closedHandler W) (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ =
    observe (closedHandler W) (E.terminal sid w b (fun y s => if key s = j then y else false) Y x g) ρ
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure => rfl
  | query_bind q next ih =>
    by_cases hx : active x
    · change observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ =
        observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ
      rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,terminal]
      · rw [obs_draw,obs_draw]
        exact congrArg _ (funext fun r => ih r _ _ _)
      · rw [obs_step,obs_step]
        exact congrArg _ (funext fun r => ih r.1 _ _ r.2)
      · by_cases hh : active (a i x).2
        · rw [reply i x hh,state]
          exact ih _ _ _ _
        · refine (inactive E sid v a key j active accept back _ _ _ _ hh).trans ?_
          exact (inactive E sid w b key j active accept back' _ _ _ _ (by rw [← state]; exact hh)).symm
      · rw [obs_step,obs_step,tables _ hx]
        exact congrArg _ (funext fun r => ih () _ _ r.2)
      · exact ih _ _ _ _
    · exact (inactive E sid v a key j active accept back _ _ _ _ hx).trans
        (inactive E sid w b key j active accept back' _ _ _ _ hx).symm

end QromOT.BatchOT.Grouped.Shape.Encoding
