import QromOT.Efficiency.Simulator.Link.LowerController
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerRun

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {W W' ι ι' τ : Type} {L I : ι → Type} {L' I' : ι' → Type}

abbrev Handler (W τ : Type) (L I : ι → Type) :=
  (q : QOp W ⊕ (Σ i, L i ↪ W)) → StateT τ PMF (QPorts W L I q)

/-- The elementary load law only constrains device operations. Setups and
protocol endpoints may answer imports with arbitrary stateful behavior. -/
def Physical (h : Handler W τ L I) : Prop :=
  ∀ n (e : Fin n ↪ W) v s, ProbOracleComp.runWith h (BasisGates.load e v) s =
    h (.inl ⟨n,e,.unitary (OracleLayout.xorConstGate v)⟩) s

theorem closed_physical (W : Type) [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref] :
    Physical (closedHandler W (Ref := Ref)) := fun _ => BasisGates.run_load

def stack (M : Machine (QPorts W' L' I') (QPorts W L I)) (h : Handler W' τ L' I') :
    Handler W (M.State × τ) L I :=
  fun q st => (ProbOracleComp.runWith h ((M.handle q).run st.1) st.2).map
    (fun ⟨⟨a,b⟩,c⟩ => (a,b,c))

theorem stack_device (M : Machine (QPorts W' L' I') (QPorts W L I)) (h : Handler W' τ L' I')
    (f : W ↪ W')
    (hdev : ∀ (op : QOp W) st, (M.handle (.inl op)).run st =
      (fun r => (r,st)) <$> ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    (op : QOp W) (st : M.State × τ) :
    stack M h (.inl op) st = (h (.inl (op.map f)) st.2).map
      (fun (r,t) => (r,st.1,t)) := by
  unfold stack
  rw [hdev, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp]
  rfl

theorem stack_emit (M : Machine (QPorts W' L' I') (QPorts W L I)) (h : Handler W' τ L' I')
    (f : W ↪ W')
    (hdev : ∀ (op : QOp W) st, (M.handle (.inl op)).run st =
      (fun r => (r,st)) <$> ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    {n : ℕ} (e : Fin n ↪ W) (l : List (Fin n)) (st : M.State × τ) :
    ProbOracleComp.runWith (stack M h) (BasisGates.emit e l) st =
      (ProbOracleComp.runWith h (BasisGates.emit (e.trans f) l) st.2).map
        (fun (r,t) => (r,st.1,t)) := by
  induction l generalizing st with
  | nil => simp [BasisGates.emit]
  | cons i l ih =>
    simp only [BasisGates.emit, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      stack_device M h f hdev, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]
    rfl

theorem stack_physical (M : Machine (QPorts W' L' I') (QPorts W L I)) (h : Handler W' τ L' I')
    (f : W ↪ W')
    (hdev : ∀ (op : QOp W) st, (M.handle (.inl op)).run st =
      (fun r => (r,st)) <$> ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    (hp : Physical h) : Physical (stack M h) := by
  intro n e v st
  rw [BasisGates.load, stack_emit M h f hdev, ← BasisGates.load, hp,
    stack_device M h f hdev]


theorem runFrom_replace (M : Machine (QPorts W' L' I') (QPorts W L I))
    (h : Handler W' τ L' I') (f : W ↪ W')
    (hdev : ∀ (op : QOp W) st, (M.handle (.inl op)).run st =
      (fun r => (r,st)) <$> ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    (hp : Physical h) {α : Type} (p : ProbOracleComp (QPorts W L I) α) (s : M.State) (t : τ) :
    ProbOracleComp.runWith h
      (M.runFrom (ProbOracleComp.simulate (CertifiedSimLower.replace BasisGates.load) p) s) t =
      ProbOracleComp.runWith h (M.runFrom p s) t := by
  rw [Machine.runWith_runFrom, Machine.runWith_runFrom]
  change PMF.map _ (ProbOracleComp.runWith (stack M h) _ (s,t)) =
    PMF.map _ (ProbOracleComp.runWith (stack M h) p (s,t))
  rw [CertifiedSimLower.runWith_replace BasisGates.load (stack M h) (stack_physical M h f hdev hp)]

/-- Relabeling an activation, including placement on a larger register, keeps
the elementary load law when it forwards device operations to those wires. -/
theorem relabel_physical
    (move : (q : _) → ProbOracleComp (QPorts W' L' I') (QPorts W L I q))
    (h : Handler W' τ L' I') (f : W ↪ W')
    (hdev : ∀ (op : QOp W), move (.inl op) =
      ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    (hp : Physical h) : Physical (fun q s => ProbOracleComp.runWith h (move q) s) := by
  let h' : Handler W τ L I := fun q s => ProbOracleComp.runWith h (move q) s
  have hd (op : QOp W) s : h' (.inl op) s = h (.inl (op.map f)) s := by
    simp only [h', hdev, ProbOracleComp.runWith_query]
  intro n e v s
  change ProbOracleComp.runWith h' _ s = _
  have he (l : List (Fin n)) (s : τ) :
      ProbOracleComp.runWith h' (BasisGates.emit e l) s =
        ProbOracleComp.runWith h (BasisGates.emit (e.trans f) l) s := by
    induction l generalizing s with
    | nil => simp [BasisGates.emit]
    | cons i l ih =>
      simp only [BasisGates.emit, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hd, ih]
      rfl
  rw [BasisGates.load, he, ← BasisGates.load, hp]
  change _ = h' (.inl ⟨n,e,.unitary (OracleLayout.xorConstGate v)⟩) s
  rw [hd]

theorem runWith_relabel_replace
    (move : (q : _) → ProbOracleComp (QPorts W' L' I') (QPorts W L I q))
    (h : Handler W' τ L' I') (f : W ↪ W')
    (hdev : ∀ (op : QOp W), move (.inl op) =
      ProbOracleComp.query (spec := QPorts W' L' I') (.inl (op.map f)))
    (hp : Physical h) {α : Type} (p : ProbOracleComp (QPorts W L I) α) (s : τ) :
    ProbOracleComp.runWith h
      (ProbOracleComp.simulate move (ProbOracleComp.simulate (CertifiedSimLower.replace BasisGates.load) p)) s =
      ProbOracleComp.runWith h (ProbOracleComp.simulate move p) s := by
  simp only [ProbOracleComp.runWith_simulate (handler := move)]
  exact CertifiedSimLower.runWith_replace BasisGates.load _
    (relabel_physical move h f hdev hp) p s

end QromOT.BatchOT.Global.CertifiedSimLowerRun
