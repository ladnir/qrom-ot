import EchoOT.BatchOT.Global.SenderRuntime
import EchoOT.BatchOT.Global.SenderNonceEnergy
import EchoOT.BatchOT.Global.ReceiverActivation

/-! # Retiming the corrupt-sender simulator's first-flight programming -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderPrefix
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort Programmable
open ReceiverActivation (Core St machine cost PublicGate plain_run publicView publicView_run)
variable {P : Params} {Sid O I : Type} {LI : I → Type} {Rep : I → Type} {a b : ℕ} [DecidableEq Sid]
variable (M : Core O I LI Rep a b) (L : Layout P Sid a b)

def PrefixSteps (allowed : (FirstNonce P → M.State) → State P Sid → Prop)
    (stop : I → M.State → Bool) : Prop :=
  ∀ f g, allowed f g → ∀ i,
    (∀ n, stop i (f n) = true) ∨
      ∃ (r : Rep i) (f' : FirstNonce P → M.State), allowed f' g ∧
        ∀ n, stop i (f n) = false ∧ ((M.handle (.inl i)).run (f n)) = pure (r,f' n)

abbrev Keys (P : Params) := FirstNonce P → P.Row → ZMod 2 → P.Key

def shadow (sid : Sid) (g : State P Sid) (keys : Keys P) (f : FirstNonce P → M.State)
    (n : FirstNonce P) : St M :=
  (f n,some (answer L (SenderNonceEnergy.installed g sid n (keys n))))

def plain (f : FirstNonce P → M.State) (n : FirstNonce P) : St M := (f n,none)

def related (sid : Sid) (allowed : (FirstNonce P → M.State) → State P Sid → Prop)
    (s t : FirstNonce P → St M) : Prop :=
  ∃ f g keys, g.registered sid = none ∧ g.spent sid = false ∧
    allowed f g ∧ s = shadow M L sid g keys f ∧ t = plain M f

theorem coupled (sid : Sid) (bank : M.State → State P Sid) (stop : I → M.State → Bool)
    (allowed : (FirstNonce P → M.State) → State P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (init : ProbComp (St M)) :
    (machine M L bank stop init).HandlerCoupled (2 * √(firstCover P)) (related M L sid allowed) cost := by
  intro q s t h
  obtain ⟨f,g,U,fr,us,hf,rfl,rfl⟩ := h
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
      exact .ret _ _ (Or.inl ⟨⟨r,fun _ => ⟨rfl,rfl⟩⟩,f',g,U,fr,us,hf',rfl,rfl⟩)
  | inr j =>
    cases j
    have eq : (fun n => ((machine M L bank stop init).handle (.inr .eval)).run (plain M f n)) =
        fun n => (do
          WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L g))
          pure ((),plain M f n)) := by
      funext n
      simp [machine,StateT.run,plain,banks f g hf n]
    rw [eq]
    exact .query (q := 0) Function.Embedding.inr _ _ _ _ (SenderNonceEnergy.install_energy L g sid U fr us)
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,f,g,U,fr,us,hf,rfl,rfl⟩))




theorem distance [Wires O] (sid : Sid)
    (bank : M.State → State P Sid) (stop : I → M.State → Bool)
    (allowed : ((FirstNonce P) → M.State) → State P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (gate : PublicGate M L bank) {Ξ : Type} (coins : ProbComp Ξ) (states : Ξ → (FirstNonce P) → M.State)
    (table : Ξ → State P Sid) (U : Ξ → Keys P)
    (fresh : ∀ x, (table x).registered sid = none) (unused : ∀ x, (table x).spent sid = false)
    (start : ∀ x, allowed (states x) (table x))
    (hi : M.init.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).map (states x))
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim LI (PublicLend a b)) (Rep ⊕ₒ PublicSpec)) α)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded (portCost (cost (I := I))) Z Q)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) :
    let initA : ProbComp (St M) := do
      let x ← coins
      let n ← ProbComp.uniform (FirstNonce P)
      return shadow M L sid (table x) (U x) (states x) n
    |(((machine M L bank stop initA).run Z ρ).toOuterMeasure E).toReal -
      ((M.run Z ρ).toOuterMeasure E).toReal| ≤ Q * (2 * √(firstCover P)) / √(Fintype.card (FirstNonce P)) := by
  intro initA
  let initB := (fun s : M.State => (s,(none : Option (Word a → Word b)))) <$> M.init
  have hb : initB.eval = M.init.eval.map (fun s => (s,none)) := ProbComp.eval_map _ _
  have hB : initB.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).map (plain M (states x)) := by
    rw [hb,hi,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext x
    rw [PMF.map_comp]
    rfl
  have ha : initA.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).map (shadow M L sid (table x) (U x) (states x)) := by
    simp only [initA,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.map,Function.comp_def]
  rw [plain_run M L bank stop gate initB hb Z ρ]
  apply QMachine.abs_sub_run_withInit_le (M := machine M L bank stop initA)
    (coupled M L sid bank stop allowed banks prefixes _) (by positivity) Z hQ coins.eval
    (fun x => shadow M L sid (table x) (U x) (states x)) (fun x => plain M (states x))
    (fun x => ⟨_,_,_,fresh x,unused x,start x,rfl,rfl⟩) initA initB ha hB ρ E

end EchoOT.BatchOT.Global.SenderPrefix
