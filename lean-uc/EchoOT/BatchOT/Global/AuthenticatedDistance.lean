import EchoOT.BatchOT.Global.AuthenticatedShadow

/-! # The adaptive salt bound with authenticated writes

Both runs process the same writes. At every public read the shadow is overlaid
on the *current* effective table. The first activation that uses the secret salt
executes unchanged, and all later calls use the same unrestricted continuation.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedShadow

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open EchoOT.BatchOTq AuthenticatedLayout
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

variable {P : Params} {Sid O I : Type} {LI Rep : I → Type} [Session Sid] [DecidableEq Sid]
variable (M : Core P Sid O I LI Rep)

abbrev State := M.State × Option (P.Salt × P.BindTable)

def cost : I ⊕ (Origin Sid × Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ
  | .inr (_, .eval) => 1
  | _ => 0

def current (g : Setup P Sid) : Programmable.State P Sid := {tables := unpack g.lookup}

def overlay (sid : Sid) (g : Setup P Sid) : Option (P.Salt × P.BindTable) → Programmable.State P Sid
  | none => current g
  | some (n,U) => ReceiverSaltBound.withBind (current g) sid
      (Receiver.Bind.gateA ((current g).tables sid).bind U n)

/-- Replace only the direct read gate until the first secret-dependent activation. -/
def machine (sid : Sid) (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (init : ProbComp (State M)) : Core P Sid O I LI Rep where
  State := State M
  init := init
  handle
    | .inl i => fun s =>
      (fun r => (r.1,(r.2, if stop i s.1 then none else s.2))) <$> ((M.handle (.inl i)).run s.1)
    | .inr (c, .program w) => fun s =>
      (fun r => (r.1,(r.2,s.2))) <$> ((M.handle (.inr (c,.program w))).run s.1)
    | .inr (_, .eval) => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (Programmable.answer
        (GlobalLayout.layout P Sid) (overlay sid (bank s.1) s.2)))
      pure ((),s)

def shadow (U : P.BindTable) (f : P.Salt → M.State) (n : P.Salt) : State M :=
  (f n, some (n,U))

def plain (f : P.Salt → M.State) (n : P.Salt) : State M := (f n,none)

def related (allowed : (P.Salt → M.State) → Setup P Sid → Prop)
    (s t : P.Salt → State M) : Prop :=
  ∃ f g U, allowed f g ∧ s = shadow M U f ∧ t = plain M f

theorem coupled (sid : Sid) (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (allowed : (P.Salt → M.State) → Setup P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (writes : WriteSteps M allowed) (init : ProbComp (State M)) :
    (machine M sid bank stop init).HandlerCoupled 2 (related M allowed) cost := by
  intro q a b h
  obtain ⟨f,g,U,hf,rfl,rfl⟩ := h
  rcases q with i | ⟨c, _ | w⟩
  · rcases prefixes f g hf i with hit | ⟨r,f',hf',step⟩
    · apply GatesCoupled.done
      · intro n
        simp [machine,StateT.run,shadow,plain,hit]
      · exact HandlerCoupled.post_refl _
    · change GatesCoupled _ _ _ (fun n => _ <$> ((M.handle (.inl i)).run (f n)))
          (fun n => _ <$> ((M.handle (.inl i)).run (f n)))
      simp only [(step _).2, shadow,plain,(step _).1,Bool.false_eq_true,ite_false]
      exact .ret _ _ (Or.inl ⟨⟨r,fun _ => ⟨rfl,rfl⟩⟩,f',g,U,hf',rfl,rfl⟩)
  · simp only [machine, StateT.run, shadow, plain, banks f g hf]
    exact .query (q := 0) Function.Embedding.inr _ _ _ _
      (ReceiverSaltBound.openingShadowEnergy (GlobalLayout.layout P Sid) (current g) sid U)
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,f,g,U,hf,rfl,rfl⟩))
  · obtain ⟨f',hf',step⟩ := writes f g hf c w
    change GatesCoupled _ _ _ (fun n => _ <$> ((M.handle (.inr (c,.program w))).run (f n)))
      (fun n => _ <$> ((M.handle (.inr (c,.program w))).run (f n)))
    simp only [step, shadow, plain]
    exact .ret _ _ (Or.inl ⟨⟨(g.program c w).1,fun _ => ⟨rfl,rfl⟩⟩,f',_,U,hf',rfl,rfl⟩)

abbrev Program (P : Params) (Sid W : Type) [Session Sid] (LI Rep : I → Type) (α : Type) :=
  ProbOracleComp (QPorts W (Sum.elim LI (Stamped (Position Sid 2) (SetupL P Sid 0)))
    (Rep ⊕ₒ Stamped (Position Sid 2) (SetupR P))) α

theorem plain_run [Wires O] (sid : Sid) (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (gate : Gate M bank) (init : ProbComp (State M))
    (hi : init.eval = M.init.eval.map (fun s => (s,none))) {W Ref α : Type} [Wires W]
    [Fintype Ref] [DecidableEq Ref] (Z : Program P Sid W LI Rep α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    M.run Z ρ = (machine M sid bank stop init).run Z ρ := by
  apply QMachine.run_eq_of_map _ _ (fun s => (s,none)) hi
  rintro (i | ⟨c, _ | w⟩) s
  · simp [machine,StateT.run]
  · rw [gate c s]
    simp only [machine,StateT.run,overlay,current]
    erw [map_bind]
    simp only [map_pure]
  · rfl

/-- A hidden-salt hop costs at most twice the number of direct evaluations
divided by the square root of the salt space. Writes carry zero query charge.
Execution time and the cost of processing writes are separate. -/
theorem distance [Wires O] [Nonempty P.Salt] (sid : Sid)
    (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (allowed : (P.Salt → M.State) → Setup P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (writes : WriteSteps M allowed) (gate : Gate M bank) {Ξ : Type} (coins : ProbComp Ξ) (states : Ξ → P.Salt → M.State)
    (table : Ξ → Setup P Sid) (U : Ξ → P.BindTable)
    (start : ∀ x, allowed (states x) (table x))
    (hi : M.init.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (states x))
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : Program P Sid W LI Rep α)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded (portCost (cost (I := I))) Z Q)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) :
    let initA : ProbComp (State M) := do
      let x ← coins
      let n ← ProbComp.uniform P.Salt
      return shadow M (U x) (states x) n
    |(((machine M sid bank stop initA).run Z ρ).toOuterMeasure E).toReal -
      ((M.run Z ρ).toOuterMeasure E).toReal| ≤ 2 * Q / √(Fintype.card P.Salt) := by
  intro initA
  let initB := (fun s : M.State => (s,(none : Option (P.Salt × P.BindTable)))) <$> M.init
  have hb : initB.eval = M.init.eval.map (fun s => (s,none)) := ProbComp.eval_map _ _
  have hB : initB.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (plain M (states x)) := by
    rw [hb,hi,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext x
    rw [PMF.map_comp]
    rfl
  have ha : initA.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (shadow M (U x) (states x)) := by
    simp only [initA,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.map,Function.comp_def]
  rw [plain_run M sid bank stop gate initB hb Z ρ]
  rw [mul_comm 2 (Q : ℝ)]
  apply QMachine.abs_sub_run_withInit_le (M := machine M sid bank stop initA)
    (coupled M sid bank stop allowed banks prefixes writes _) (by norm_num) Z hQ coins.eval
    (fun x => shadow M (U x) (states x)) (fun x => plain M (states x))
    (fun x => ⟨_,_,_,start x,rfl,rfl⟩) initA initB ha hB ρ E

end EchoOT.BatchOT.Global.AuthenticatedShadow
