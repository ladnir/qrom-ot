import EchoOT.BatchOT.Global.ReceiverShadow

/-! # A salt shadow until an atomic activation of a stateful machine

A scheduled activation either has a common salt-independent reply and retains
the hidden-salt family, or enters the common continuation. In the latter case
we execute the entire original handler, including its setup calls, quantum
operations and post-trigger state. This lets later mailboxes and delivery
depend on the full transcript of that activation.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverActivation

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort Programmable

variable {P : Params} {Sid O I : Type} {LI : I → Type} {Rep : I → Type} {a b : ℕ}
abbrev Core (O I : Type) (LI : I → Type) (Rep : I → Type) (a b : ℕ) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (Sum.elim LI (PublicLend a b)) (Rep ⊕ₒ PublicSpec)

variable (M : Core O I LI Rep a b) (L : Layout P Sid a b)

abbrev St (M : Core O I LI Rep a b) := M.State × Option (Word a → Word b)

def machine (bank : M.State → State P Sid) (stop : I → M.State → Bool) (init : ProbComp (St M)) :
    Core O I LI Rep a b where
  State := St M
  init := init
  handle
    | .inl i => fun s =>
      (fun r => (r.1,(r.2, if stop i s.1 then none else s.2))) <$> ((M.handle (.inl i)).run s.1)
    | .inr .eval => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (s.2.getD (answer L (bank s.1))))
      pure ((),s)

def cost : I ⊕ Public → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Only the pre-trigger classical activations need a salt-independent
reply. The activation that consumes the secret can expose arbitrary data. -/
def PrefixSteps (allowed : (P.Salt → M.State) → State P Sid → Prop)
    (stop : I → M.State → Bool) : Prop :=
  ∀ f g, allowed f g → ∀ i,
    (∀ n, stop i (f n) = true) ∨
      ∃ (r : Rep i) (f' : P.Salt → M.State), allowed f' g ∧
        ∀ n, stop i (f n) = false ∧ ((M.handle (.inl i)).run (f n)) = pure (r,f' n)

variable [DecidableEq Sid]
def shadow (sid : Sid) (g : State P Sid) (U : P.BindTable) (f : P.Salt → M.State)
    (n : P.Salt) : St M :=
  (f n, some (answer L (ReceiverSaltBound.withBind g sid
    (Receiver.Bind.gateA (g.tables sid).bind U n))))

def plain (f : P.Salt → M.State) (n : P.Salt) : St M := (f n,none)

def related (sid : Sid) (allowed : (P.Salt → M.State) → State P Sid → Prop)
    (s t : P.Salt → St M) : Prop :=
  ∃ f g U, allowed f g ∧ s = shadow M L sid g U f ∧ t = plain M f

theorem coupled (sid : Sid) (bank : M.State → State P Sid) (stop : I → M.State → Bool)
    (allowed : (P.Salt → M.State) → State P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (init : ProbComp (St M)) :
    (machine M L bank stop init).HandlerCoupled 2 (related M L sid allowed) cost := by
  intro q s t h
  obtain ⟨f,g,U,hf,rfl,rfl⟩ := h
  cases q with
  | inl i =>
    rcases prefixes f g hf i with hit | ⟨r,f',hf',step⟩
    · apply GatesCoupled.done
      · intro n
        simp [machine,StateT.run,shadow,plain,hit]
      · exact HandlerCoupled.post_refl _
    · change GatesCoupled _ _ _ (fun n => _ <$> ((M.handle (.inl i)).run (f n)))
          (fun n => _ <$> ((M.handle (.inl i)).run (f n)))
      simp only [(step _).2, shadow,plain,(step _).1,Bool.false_eq_true,ite_false]
      exact .ret _ _ (Or.inl ⟨⟨r,fun _ => ⟨rfl,rfl⟩⟩,f',g,U,hf',rfl,rfl⟩)
  | inr j =>
    cases j
    have eq : (fun n => ((machine M L bank stop init).handle (.inr .eval)).run (plain M f n)) =
        fun n => (do
          WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L g))
          pure ((),plain M f n)) := by
      funext n
      simp [machine,StateT.run,plain,banks f g hf n]
    rw [eq]
    exact .query (q := 0) Function.Embedding.inr _ _ _ _ (ReceiverSaltBound.openingShadowEnergy L g sid U)
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,f,g,U,hf,rfl,rfl⟩))


/-- The public core itself uses the full shared XOR on the lent wires. -/
def PublicGate (bank : M.State → State P Sid) : Prop :=
  ∀ s, ((M.handle (.inr .eval)).run s) = (do
    WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L (bank s)))
    pure ((),s))

omit [DecidableEq Sid] in
theorem plain_run [Wires O] (bank : M.State → State P Sid) (stop : I → M.State → Bool)
    (gate : PublicGate M L bank) (init : ProbComp (St M))
    (hi : init.eval = M.init.eval.map (fun s => (s,none))) {W Ref α : Type} [Wires W]
    [Fintype Ref] [DecidableEq Ref] (Z : ProbOracleComp (QPorts W _ _) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    M.run Z ρ = (machine M L bank stop init).run Z ρ := by
  apply QMachine.run_eq_of_map _ _ (fun s => (s,none)) hi
  rintro (i | ⟨⟩) s
  · simp [machine,StateT.run]
  · rw [gate s]
    simp only [machine,StateT.run,Option.getD_none]
    erw [map_bind]
    simp only [map_pure]

/-- Direct comparison with the whole stateful core. The salt is private and
independent of the common draw x. A public query costs one for any address
superposition. All internal computations of the triggering activation are
shared exactly, irrespective of how much time they take. -/
theorem distance [Wires O] [Nonempty P.Salt] (sid : Sid)
    (bank : M.State → State P Sid) (stop : I → M.State → Bool)
    (allowed : (P.Salt → M.State) → State P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (gate : PublicGate M L bank) {Ξ : Type} (coins : ProbComp Ξ) (states : Ξ → P.Salt → M.State)
    (table : Ξ → State P Sid) (U : Ξ → P.BindTable)
    (start : ∀ x, allowed (states x) (table x))
    (hi : M.init.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (states x))
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim LI (PublicLend a b)) (Rep ⊕ₒ PublicSpec)) α)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded (portCost (cost (I := I))) Z Q)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) :
    let initA : ProbComp (St M) := do
      let x ← coins
      let n ← ProbComp.uniform P.Salt
      return shadow M L sid (table x) (U x) (states x) n
    |(((machine M L bank stop initA).run Z ρ).toOuterMeasure E).toReal -
      ((M.run Z ρ).toOuterMeasure E).toReal| ≤ 2 * Q / √(Fintype.card P.Salt) := by
  intro initA
  let initB := (fun s : M.State => (s,(none : Option (Word a → Word b)))) <$> M.init
  have hb : initB.eval = M.init.eval.map (fun s => (s,none)) := ProbComp.eval_map _ _
  have hB : initB.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (plain M (states x)) := by
    rw [hb,hi,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext x
    rw [PMF.map_comp]
    rfl
  have ha : initA.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (shadow M L sid (table x) (U x) (states x)) := by
    simp only [initA,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.map,Function.comp_def]
  rw [plain_run M L bank stop gate initB hb Z ρ]
  rw [mul_comm 2 (Q : ℝ)]
  apply QMachine.abs_sub_run_withInit_le (M := machine M L bank stop initA)
    (coupled M L sid bank stop allowed banks prefixes _) (by norm_num) Z hQ coins.eval
    (fun x => shadow M L sid (table x) (U x) (states x)) (fun x => plain M (states x))
    (fun x => ⟨_,_,_,start x,rfl,rfl⟩) initA initB ha hB ρ E


section Restrict
variable {C : Type} {LC : C → Type} {RC : C → Type}
variable (F : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
  (Sum.elim LI (Sum.elim (PublicLend a b) LC)) (Rep ⊕ₒ (PublicSpec ⊕ₒ RC)))

/-- Remove the direct control branch from the environment's exports. Internal
calls made by the assembled global machine still use its full setup. -/
def publicView : Core O I LI Rep a b where
  State := F.State
  init := F.init
  handle
    | .inl q => F.handle (.inl q)
    | .inr q => F.handle (.inr (.inl q))

theorem publicView_runFrom {W α : Type}
    (Y : ProbOracleComp (QPorts W (Sum.elim LI (PublicLend a b)) (Rep ⊕ₒ PublicSpec)) α)
    (s : F.State) :
    (F.host W).runFrom (ProbOracleComp.simulate SetupPorts.includePublic Y) s =
      ((publicView F).host W).runFrom Y s := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure x => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    conv_lhs => erw [Machine.runFrom_bind, Machine.runFrom_sample]
    conv_rhs => erw [Machine.runFrom_bind, Machine.runFrom_sample]
    simp only [bind_map_left]
    exact bind_congr fun i => ih i s
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind]
    conv_lhs => erw [Machine.runFrom_bind]
    conv_rhs => erw [Machine.runFrom_bind]
    have h : (F.host W).runFrom
        (ProbOracleComp.simulate SetupPorts.includePublic (ProbOracleComp.query q)) s =
        ((publicView F).host W).runFrom (ProbOracleComp.query q) s := by
      erw [ProbOracleComp.simulate_query]
      rcases q with _ | ⟨q,e⟩
      · rfl
      · cases q <;> rfl
    erw [h]
    exact bind_congr fun t => ih t.1 t.2

theorem publicView_run [Wires O] {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : ProbOracleComp (QPorts W (Sum.elim LI (PublicLend a b)) (Rep ⊕ₒ PublicSpec)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    F.run (ProbOracleComp.simulate SetupPorts.includePublic Y) ρ = (publicView F).run Y ρ := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  simp only [publicView_runFrom]
  rfl

end Restrict
end EchoOT.BatchOT.Global.ReceiverActivation
