import EchoOT.BatchOT.Global.PassiveFlat

/-! # Remembering the first local activation of the passive FS adapter -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EchoOT.BatchOT.Global.PassiveMarked
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open PassiveRuntime (Active Phase)
open ReceiverRuntime (Schedule)
variable {P : Params} {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Device (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card W) Ref Unit
abbrev St (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  (Option (Phase P) × BatchState P) × Device W Ref

def erase (v : Compact.PassiveView P) : St P W Ref → ReceiverReduced.QState (PassiveFlat.Data P) W Ref
  | ((p,f),d) => ((⟨v,p.getD .keys⟩,f),d)

/-- All scheduled activations preserve the initially drawn transcript prefix. -/
theorem classical_view (v : Compact.PassiveView P) (ph : Phase P) (f : BatchState P) (q : Schedule P) :
    (fun (r,a,f') => (r,(⟨v,a.phase⟩ : Active P),f')) <$>
      PassiveFlat.classical q ⟨v,ph⟩ f = PassiveFlat.classical q ⟨v,ph⟩ f := by
  cases q with
  | inject | read => rfl
  | deliver i =>
    fin_cases i <;> cases ph <;> simp [PassiveFlat.classical, PassiveFlat.output,PassiveRuntime.emit]
    all_goals split <;> simp

def schedule (v : Compact.PassiveView P) (q : Schedule P) (p : Option (Phase P)) (f : BatchState P)
    (d : Device W Ref) :=
  (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f).eval.map
    (fun (r,a,f') => (Sum.inr (α := Option (OTOutput P.Output)) r,((some a.phase,f'),d)))

def hash (T : Tables P) (h : HashPort) (e : FS.lend P (h.command P) ↪ W)
    (p : Option (Phase P)) (f : BatchState P) (d : Device W Ref) :=
  let w := (h.wires P).trans ((Equiv.emptySum Empty _).toEmbedding.trans e)
  (closedHandler W (.inl ⟨_,w,.unitary (xorGate (portAnswer T h))⟩) d).map fun (_,d') =>
    (Sum.inr (α := Option (OTOutput P.Output)) (none : Option (FS.Message P)),((some (p.getD .keys),f),d'))

def act (T : Tables P) (v : Compact.PassiveView P) : (q : QOp W ⊕ (Σ i, SenderSim.RL P i ↪ W)) →
    StateT (St P W Ref) PMF (ReceiverWide.Target P W q)
  | .inl op,(s,d) => (closedHandler W (.inl op) d).map fun (r,d') => (r,s,d')
  | .inr ⟨.inl (i,x),_⟩,((p,f),d) =>
      let u := inputStep i x f
      PMF.pure (u.1,(p,u.2),d)
  | .inr ⟨.inr (.inl _),_⟩,s => PMF.pure (.inl none,s)
  | .inr ⟨.inr (.inr (.deliver i)),_⟩,((p,f),d) => schedule v (.deliver i) p f d
  | .inr ⟨.inr (.inr (.read i)),_⟩,((p,f),d) => schedule v (.read i) p f d
  | .inr ⟨.inr (.inr (.inject i m)),_⟩,((p,f),d) => schedule v (.inject i m) p f d
  | .inr ⟨.inr (.inr .main),e⟩,((p,f),d) => hash T .main e p f d
  | .inr ⟨.inr (.inr .bind),e⟩,((p,f),d) => hash T .bind e p f d
  | .inr ⟨.inr (.inr .first),e⟩,((p,f),d) => hash T .first e p f d
  | .inr ⟨.inr (.inr .challenge),e⟩,((p,f),d) => hash T .challenge e p f d

theorem schedule_map (v : Compact.PassiveView P) (q : Schedule P) (p : Option (Phase P))
    (f : BatchState P) {β : Type} (K : Option (FS.Message P) × Active P × BatchState P → β) :
    (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f).eval.map (fun (r,a,f') => K (r,⟨v,a.phase⟩,f')) =
      (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f).eval.map K := by
  have h := congrArg (fun c => PMF.map K (ProbComp.eval c)) (classical_view v (p.getD .keys) f q)
  simpa only [ProbComp.eval_map,PMF.map_comp,Function.comp_def] using h

theorem forget (T : Tables P) (v : Compact.PassiveView P) (Y : ProbOracleComp (ReceiverWide.Target P W) α)
    (s : St P W Ref) :
    (ProbOracleComp.runWith (act T v) Y s).map Prod.fst =
      (ProbOracleComp.runWith (PassiveFlat.act T) Y (erase v s)).map Prod.fst := by
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (erase v) (fun _ => True) (by simp)
  · rintro (op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | q),e⟩) ⟨⟨p,f⟩,d⟩ _
    · rw [act,PMF.map_comp]; rfl
    · simp only [act,erase,PassiveFlat.act,PMF.pure_map]
    · simp only [act,erase,PassiveFlat.act,PMF.pure_map]
    · have hs (j : Schedule P) :
          (schedule v j p f d).map (fun (r,s') => (r,erase v s')) =
            (PassiveFlat.classical j ⟨v,p.getD .keys⟩ f).eval.map (fun (r,a,f') => (.inr r,(a,f'),d)) := by
        rw [schedule,PMF.map_comp]
        exact schedule_map v j p f (fun (r,a,f') => (Sum.inr r,(a,f'),d))
      cases q <;> first
      | (rw [act,hash,PMF.map_comp]; rfl)
      | (apply hs)
  · trivial

end EchoOT.BatchOT.Global.PassiveMarked
