module

public import QromOT.Security.OracleSimulation.ReceiverDelayed
public import QromOT.Security.OracleSimulation.ReceiverInvariant

/-! # Table-served classical receiver messages match the delayed simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Receiver.Glue QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Hidden
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {R : RowsPart P} {U V : Type}

/-- On the submitted message itself, network delivery and injection have the same reveal test. -/
def readsOpposite (s : SimState P R) (m : Flight P) : Prop :=
  ∃ f1 ρ, s.phase = .wait3 f1 ∧ m = .f3 ρ

noncomputable def delayedSend (s : SimState P R) (m : Flight P) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (NetR P × SimState P R) := by
  classical
  exact if readsOpposite s m then do
    let o ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
    Prod.map id (setOpposite s.x.1) <$> simSend (setOpposite (fun p => o p.2.2) s) m
  else simSend s m

section Tables

variable [Nonempty P.Table] [Nonempty P.Offset]

/-- The fourth-flight draw, fifth-flight ideal calls, ignored messages and every retry
agree as open oracle programs on the actual paired table handlers. -/
theorem tables_delayedSend {O L : Type} (e : (O ⊕ (Empty ⊕ Empty)) ⊕ L ↪ U)
    (encS : ProbComp P.EncCoins) (s : Memory P) (m : Flight P) (T : P.Table) (Hb : P.BindTable)
    (W : WTab P) (hv : valid s) :
    (fun z => (z.1.1, withTables encS z.1.2 z.2.1 z.2.2 W)) <$>
        ((tables P).below O e).runFrom (send encS s m) (T,Hb) =
      delayedSend (V := U) (withTables encS s T Hb W) m := by
  by_cases hr : readsOpposite (withTables encS s T Hb W) m
  · obtain ⟨f1,ρ,hp,rfl⟩ := hr
    change s.phase = .wait3 f1 at hp
    have pg : s.programmed = none := by simpa only [valid, hp] using hv
    rw [tables_send_f3 e encS s f1 ρ hp T Hb]
    have hy : readsOpposite (withTables encS s T Hb W) (.f3 ρ) := ⟨f1,ρ,hp,rfl⟩
    simp only [delayedSend, hy, ↓reduceIte, map_bind]
    congr 1
    funext o
    simp only [simSend, setOpposite, withTables, hp, pg, map_pure]
    rfl
  · simp only [delayedSend, hr, ↓reduceIte]
    exact tables_send_other e encS s m (fun f1 ρ h₁ h₂ => hr ⟨f1,ρ,h₁,h₂⟩) T Hb W

end Tables

/-- Renaming the ambient wires of a functionality call preserves its empty lending. -/
theorem wireMap_callF (g : FQ P) (e : U ↪ V) :
    ProbOracleComp.simulate (wireMap e) (callF g) = callF (V := V) g := by
  simp only [callF, ProbOracleComp.simulate_query, wireMap_inr]
  congr 2
  apply congrArg (fun l : FLend P g ↪ V => (⟨g,l⟩ : Σ q, FLend P q ↪ V))
  cases g <;> exact Subsingleton.elim _ _

private theorem wireMap_simF5 (s : SimState P R) (m : P.Flight5) (e : U ↪ V) :
    ProbOracleComp.simulate (wireMap e) (simF5 s m) = simF5 (V := V) s m := by
  simp only [simF5, ProbOracleComp.simulate_bind, wireMap_callF]
  congr 1
  funext st
  split
  · simp only [ProbOracleComp.simulate_bind, wireMap_callF]
    congr 1
    funext _
    congr 1
    funext _
    congr 1
    funext o
    split <;> rfl
  · rfl

private theorem wireMap_simSend (s : SimState P R) (m : Flight P) (e : U ↪ V) :
    ProbOracleComp.simulate (wireMap e) (simSend s m) = simSend (V := V) s m := by
  cases hp : s.phase <;> cases m <;> simp only [simSend, hp] <;> first
    | exact wireMap_simF5 _ _ _
    | rfl

theorem wireMap_delayedSend (s : SimState P R) (m : Flight P) (e : U ↪ V) :
    ProbOracleComp.simulate (wireMap e) (delayedSend s m) = delayedSend (V := V) s m := by
  unfold delayedSend
  split
  · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_map, wireMap_simSend]
  · exact wireMap_simSend _ _ _

/-- Interpret noncoherent network activations using the delayed message handler. -/
noncomputable def msgNet (q : NetQ P) (s : SimState P R) :
    ProbOracleComp (QPorts V (FLend P) (FSpec P)) (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R) :=
  match q with
  | .deliver i =>
    if i = 0 then match s.rOut with
      | some m => Prod.map .inr id <$> delayedSend s m
      | none => pure (.inr none,s)
    else pure (.inr none,s)
  | .read i => pure (.inr (if i = 0 then s.out else s.rOut),s)
  | .inject i m =>
    if i = 0 then pure (.inr none,s)
    else Prod.map .inr id <$> delayedSend {s with rOut := some m} m
  | .ro _ => pure (.inr none,s)

/-- On all classical network activations the only fresh-vector draw is at the delayed message. -/
theorem delayedNet_msgs (q : NetQ P) (s : SimState P R) (hq : ∀ g, q ≠ .ro g) :
    delayedNet q s = msgNet (V := Empty ⊕ LN P q) q s := by
  classical
  cases q with
  | ro g => exact (hq g rfl).elim
  | read i => simp [delayedNet, revealsOpposite, simNet, msgNet]
  | inject i m =>
    by_cases hi : i = 0
    · simp [delayedNet, revealsOpposite, simNet, msgNet, hi]
    · let s' := {s with rOut := some m}
      have iff : revealsOpposite (.inject i m) s ↔ readsOpposite s' m := by
        simp [revealsOpposite, readsOpposite, hi, s']
      rw [delayedNet, msgNet, ite_eq_right hi]
      by_cases h : readsOpposite s' m
      · rw [ite_eq_left (iff.mpr h), delayedSend, ite_eq_left h, map_bind]
        congr 1
        funext o
        simp only [simNet, hi, ↓reduceIte, Functor.map_map]
        rfl
      · rw [ite_eq_right (fun x => h (iff.mp x)), delayedSend, ite_eq_right h]
        simp only [simNet, hi, ↓reduceIte]
  | deliver i =>
    by_cases hi : i = 0
    · cases ho : s.rOut with
      | none => simp [delayedNet, revealsOpposite, simNet, msgNet, hi, ho]
      | some m =>
        have iff : revealsOpposite (.deliver i) s ↔ readsOpposite s m := by
          simp [revealsOpposite, readsOpposite, hi, ho]
        simp only [delayedNet, msgNet, ite_eq_left hi, ho]
        by_cases h : readsOpposite s m
        · rw [ite_eq_left (iff.mpr h), delayedSend, ite_eq_left h, map_bind]
          congr 1
          funext o
          have hro : (setOpposite (fun p => o p.2.2) s).rOut = some m := ho
          simp only [simNet, hi, hro, ↓reduceIte, Functor.map_map]
          rfl
        · rw [ite_eq_right (fun x => h (iff.mp x)), delayedSend, ite_eq_right h]
          simp only [simNet, hi, ho, ↓reduceIte]
    · simp [delayedNet, revealsOpposite, simNet, msgNet, hi]

theorem wireMap_msgNet (q : NetQ P) (s : SimState P R) (e : U ↪ V) :
    ProbOracleComp.simulate (wireMap e) (msgNet q s) = msgNet (V := V) q s := by
  cases q with
  | ro | read => rfl
  | inject i m =>
    simp only [msgNet]
    split
    · rfl
    · rw [ProbOracleComp.simulate_map, wireMap_delayedSend]
  | deliver i =>
    simp only [msgNet]
    split
    · split
      · rw [ProbOracleComp.simulate_map, wireMap_delayedSend]
      · rfl
    · rfl

/-- The whole classical network handler runs correctly at arbitrary placements, with every
table state retained and with the application's single programmed cell represented in memory. -/
theorem tables_net_msgs [Nonempty P.Table] [Nonempty P.Offset] (q : NetQ P) (hq : ∀ g, q ≠ .ro g)
    (e : (Empty ⊕ (Empty ⊕ Empty)) ⊕ LN P q ↪ U) (encS : ProbComp P.EncCoins) (s : Memory P)
    (T : P.Table) (Hb : P.BindTable) (W : WTab P) (hv : valid s) :
    (fun z => (z.1.1, withTables encS z.1.2 z.2.1 z.2.2 W)) <$>
      ((tables P).below Empty e).runFrom (net encS q s) (T,Hb) =
        msgNet (V := U) q (withTables encS s T Hb W) := by
  have forward (s' : Memory P) (m : Flight P) (h : valid s') :
      (fun z => (z.1.1, withTables encS z.1.2 z.2.1 z.2.2 W)) <$>
        ((tables P).below Empty e).runFrom (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id
          <$> send encS s' m) (T,Hb) =
      Prod.map Sum.inr id <$> delayedSend (V := U) (withTables encS s' T Hb W) m := by
    erw [Machine.runFrom_map, ← tables_delayedSend e encS s' m T Hb W h,
      Functor.map_map, Functor.map_map]
    rfl
  cases q with
  | ro g => exact (hq g rfl).elim
  | read i => rfl
  | inject i m =>
    by_cases hi : i = 0
    · simp only [net, msgNet, hi, ↓reduceIte]; rfl
    · simp only [net, msgNet, hi, ↓reduceIte]
      exact forward {s with rOut := some m} m hv
  | deliver i =>
    by_cases hi : i = 0
    · cases ho : s.rOut with
      | none =>
        have h : (withTables encS s T Hb W).rOut = none := ho
        simp only [net, msgNet, hi, ↓reduceIte, ho, h]; rfl
      | some m =>
        have h : (withTables encS s T Hb W).rOut = some m := ho
        simp only [net, msgNet, hi, ↓reduceIte, ho, h]
        exact forward s m hv
    · simp only [net, msgNet, hi, ↓reduceIte]; rfl
end QromOT.BatchOTq.Compact.ReceiverCore
