module

public import EchoOT.BatchOTq.Sender.Bridge.E2
import CslibFrontier.Probability.PMF.Bind

/-!
# The erase lemma: steps 4b and 8b

Hybrids 4 and 8 exist in two versions: the **full** one, `M.comp (hashOf H)`, where `M` receives
the extracted address `ê` of `H = extractableHash P`, and the **blind** one,
`M.comp (hashOfBlind (forget H))`, where `M` receives `none`. E1 and E2 hold in the blind one;
D2's invariant `(h_S, e_S) = (t, ê) ∧ (mark → bad)` holds in the full one. This file identifies
them when the extract reply only reaches ghost fields of `M`.

The hypothesis is stated for a map `g : M.State → τ`, the state without its ghosts:
`UpToExtract R p₁ p₂` says that two programs of a packet-hash client make the same calls (the
same samples, device operations, `query` on the same wires, and `read p`), with `R`-related
continuations on the same reply, and `extract t` at the same `t`, with `R`-related continuations
on **any** two replies; at the leaves `R` holds. If every activation of `M` from two states with
the same `g` is `UpToExtract` with the relation "same reply, same `g`", then the full and blind
composites have the same joint law of the output, `g` of `M`'s final state, and the oracle's final
state (`runState_erase`), for every `H`, every program and every start state.

The proof runs the two composites in lockstep (`Lockstep`): programs that make the same calls,
with related continuations on the same reply. The activations of `hashOf H` and of
`hashOfBlind (forget H)` are one program of `H`, mapped; so an `UpToExtract` pair of programs run
against them is in lockstep, the replies of `extract` being absorbed by the hypothesis
(`lockstep_runFrom_hashOf`). Activations in lockstep from related states give runs with the same
law up to the relation (`runState_map_eq_of_lockstep`, the `runState` form of
`QMachine.run_eq_of_rel`).

## Main definitions

* `Lockstep`: two programs making the same calls, related at the leaves.
* `UpToExtract`: two packet-hash programs making the same calls, `extract`'s reply aside.

## Main results

* `Lockstep.bind_eq`, `Lockstep.bind`, `Lockstep.map`, `Lockstep.simulate`: the lockstep calculus.
* `runState_map_eq_of_lockstep`: closed machines with activations in lockstep.
* `UpToExtract.simulate_wireMap`, `lockstep_runFrom_hashOf`, `lockstep_comp_handle`.
* `runState_erase`: the joint laws agree.
* `run_erase`: the output laws agree (the exact steps 4b and 8b).
* `succProbability_hashBook_bad_le_full`: E2 for the full composite.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Bridge

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction Cslib.Crypto

attribute [local instance] packetOrder

/-! ### Programs in lockstep -/

section Lockstep

variable {ι : Type} {spec : ι → Type} {α β γ δ : Type}

/-- **Two programs in lockstep**: they make the same calls, with continuations in lockstep on the
same reply, and their results are related by `R`. -/
inductive Lockstep (R : α → β → Prop) : OracleComp spec α → OracleComp spec β → Prop
  /-- Two returned values, related by `R`. -/
  | pure {a : α} {b : β} (h : R a b) :
      Lockstep R (PFunctor.FreeM.pure a) (PFunctor.FreeM.pure b)
  /-- The same call, with continuations in lockstep on every reply. -/
  | liftBind (i : ι) {c₁ : spec i → OracleComp spec α} {c₂ : spec i → OracleComp spec β}
      (h : ∀ y, Lockstep R (c₁ y) (c₂ y)) :
      Lockstep R (PFunctor.FreeM.liftBind i c₁) (PFunctor.FreeM.liftBind i c₂)

namespace Lockstep

/-- A program is in lockstep with itself, for a reflexive relation. -/
theorem refl {R : α → α → Prop} (hR : ∀ a, R a a) (p : OracleComp spec α) : Lockstep R p p := by
  induction p with
  | pure a => exact .pure (hR a)
  | liftBind i c ih => exact .liftBind i ih

/-- A weaker relation. -/
theorem mono {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) {p₁ : OracleComp spec α}
    {p₂ : OracleComp spec β} (h : Lockstep R p₁ p₂) : Lockstep R' p₁ p₂ := by
  induction h with
  | pure hab => exact .pure (hR _ _ hab)
  | liftBind i _ ih => exact .liftBind i ih

/-- **Programs in lockstep, followed by continuations that agree on related results, are equal.** -/
theorem bind_eq {R : α → β → Prop} {p₁ : OracleComp spec α} {p₂ : OracleComp spec β}
    (h : Lockstep R p₁ p₂) {k₁ : α → OracleComp spec γ} {k₂ : β → OracleComp spec γ}
    (hk : ∀ a b, R a b → k₁ a = k₂ b) : p₁ >>= k₁ = p₂ >>= k₂ := by
  induction h with
  | pure hab => exact hk _ _ hab
  | liftBind i _ ih =>
    exact congrArg (PFunctor.FreeM.liftBind (P := PFunctor.mk ι spec) i) (funext ih)

/-- **Sequencing in lockstep.** -/
theorem bind {R : α → β → Prop} {R' : γ → δ → Prop} {p₁ : OracleComp spec α}
    {p₂ : OracleComp spec β} (h : Lockstep R p₁ p₂) {k₁ : α → OracleComp spec γ}
    {k₂ : β → OracleComp spec δ} (hk : ∀ a b, R a b → Lockstep R' (k₁ a) (k₂ b)) :
    Lockstep R' (p₁ >>= k₁) (p₂ >>= k₂) := by
  induction h with
  | pure hab => exact hk _ _ hab
  | liftBind i _ ih => exact .liftBind i ih

/-- **Postprocessing both results.** -/
theorem map {R : γ → δ → Prop} {f : α → γ} {g : β → δ} {p₁ : OracleComp spec α}
    {p₂ : OracleComp spec β} (h : Lockstep (fun a b => R (f a) (g b)) p₁ p₂) :
    Lockstep R (f <$> p₁) (g <$> p₂) := by
  induction h with
  | pure hab => exact .pure hab
  | liftBind i _ ih => exact .liftBind i ih

/-- **Postprocessing the second result.** -/
theorem map_right {R : α → δ → Prop} {g : β → δ} {p₁ : OracleComp spec α}
    {p₂ : OracleComp spec β} (h : Lockstep (fun a b => R a (g b)) p₁ p₂) :
    Lockstep R p₁ (g <$> p₂) := by
  induction h with
  | pure hab => exact .pure hab
  | liftBind i _ ih => exact .liftBind i ih

/-- **Substituting the calls** of both programs by the same programs. -/
theorem simulate {Q Q' : Type} {sp : Q → Type} {sp' : Q' → Type}
    (hnd : (q : Q) → ProbOracleComp sp' (sp q)) {R : α → β → Prop} {p₁ : ProbOracleComp sp α}
    {p₂ : ProbOracleComp sp β} (h : Lockstep R p₁ p₂) :
    Lockstep R (ProbOracleComp.simulate hnd p₁) (ProbOracleComp.simulate hnd p₂) := by
  induction h with
  | pure hab => exact .pure hab
  | @liftBind i c₁ c₂ _ ih =>
    change Lockstep R (ProbOracleComp.simulate hnd (OracleComp.query i >>= c₁))
      (ProbOracleComp.simulate hnd (OracleComp.query i >>= c₂))
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind]
    exact Lockstep.bind (Lockstep.refl (R := Eq) (fun _ => rfl) _) fun a b hab => by
      subst hab
      exact ih a

end Lockstep

end Lockstep

/-! ### Closed machines in lockstep -/

section Closed

variable {O ιE : Type} {LE : ιE → Type} {E : ιE → Type} {WZ α : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- `runState` with the final state mapped by `π`, as a bind over the initial state. -/
theorem runState_map_eq_bind (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    {γ : Type} (π : M.State → γ) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState Z ρ).map (Prod.map id π) = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        ((M.host WZ).runFrom Z s >>= fun y => pure (y.1, π y.2))
        (zeroExtend ρ (Wires.card O))).map Prod.fst := by
  rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.map_comp, bind_pure_comp, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

/-- **Closed machines with activations in lockstep**: let `R` relate the states of two machines
with the same register, and `π₁`, `π₂` agree on related states. If from related states the two
activations are in lockstep, with the same reply and related final states, and the initial laws
are coupled on related pairs, then every program run against the two machines has the same joint
law of output and final state, up to `π₁`, `π₂`. The `runState` form of `QMachine.run_eq_of_rel`
for activations in lockstep. -/
theorem runState_map_eq_of_lockstep
    (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (R : M₁.State → M₂.State → Prop) {γ : Type} (π₁ : M₁.State → γ) (π₂ : M₂.State → γ)
    (hπ : ∀ s₁ s₂, R s₁ s₂ → π₁ s₁ = π₂ s₂)
    (step : ∀ q s₁ s₂, R s₁ s₂ → Lockstep (fun x y => x.1 = y.1 ∧ R x.2 y.2)
      ((M₁.handle q).run s₁) ((M₂.handle q).run s₂))
    (init : ∃ ν : PMF (M₁.State × M₂.State), (∀ x ∈ ν.support, R x.1 x.2) ∧
      M₁.init.eval = ν.map Prod.fst ∧ M₂.init.eval = ν.map Prod.snd)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M₁.runState Z ρ).map (Prod.map id π₁) = (M₂.runState Z ρ).map (Prod.map id π₂) := by
  obtain ⟨ν, hν, h₁, h₂⟩ := init
  rw [runState_map_eq_bind, runState_map_eq_bind, h₁, h₂, PMF.bind_map, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hrun := Machine.runFrom_intertwine (M₁.host WZ) (M₂.host WZ) (fun _ => True) R Z
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) x.1 x.2 (hν x hx)
    (fun y => pure (y.1, π₁ y.2)) (fun y => pure (y.1, π₂ y.2))
    (fun a s₁ s₂ h => by rw [hπ s₁ s₂ h]) fun q s₁ s₂ k₁ k₂ _ hR hk => by
      rcases q with op | ⟨i, e⟩
      · rw [QMachine.host_handle_inl, QMachine.host_handle_inl, bind_map_left, bind_map_left]
        exact bind_congr fun a => hk a s₁ s₂ hR
      · rw [QMachine.host_handle_inr, QMachine.host_handle_inr]
        refine ((step i s₁ s₂ hR).simulate _).bind_eq fun a b hab => ?_
        obtain ⟨r₁, t₁⟩ := a
        obtain ⟨r₂, t₂⟩ := b
        obtain ⟨hr, ht⟩ := hab
        dsimp only at hr ht
        subst hr
        exact hk r₁ t₁ t₂ ht
  simp only [Function.comp_apply, hrun]

end Closed

/-! ### Packet-hash programs equal up to `extract` -/

section UpToExtract

variable {P : Params}

/-- **Two packet-hash programs equal up to the replies of `extract`**: they make the same calls,
the same samples, device operations, `query` on the same wires and `read p`, with continuations
related on the same reply, and `extract t` at the same `t`, with continuations related on **any**
two replies; at the leaves `R` holds. -/
inductive UpToExtract {W α β : Type} (R : α → β → Prop) :
    ProbOracleComp (HashPorts P W) α → ProbOracleComp (HashPorts P W) β → Prop
  /-- Two returned values, related by `R`. -/
  | pure {a : α} {b : β} (h : R a b) :
      UpToExtract R (PFunctor.FreeM.pure a) (PFunctor.FreeM.pure b)
  /-- The same private sample. -/
  | sample (k : ℕ) {c₁ : Fin (k + 1) → ProbOracleComp (HashPorts P W) α}
      {c₂ : Fin (k + 1) → ProbOracleComp (HashPorts P W) β} (h : ∀ i, UpToExtract R (c₁ i) (c₂ i)) :
      UpToExtract R (PFunctor.FreeM.liftBind (Sum.inl k) c₁)
        (PFunctor.FreeM.liftBind (Sum.inl k) c₂)
  /-- The same device operation. -/
  | op (op : QOp W) {c₁ : QDevice W op → ProbOracleComp (HashPorts P W) α}
      {c₂ : QDevice W op → ProbOracleComp (HashPorts P W) β}
      (h : ∀ y, UpToExtract R (c₁ y) (c₂ y)) :
      UpToExtract R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op)) c₁)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op)) c₂)
  /-- The same coherent query, on the same wires. -/
  | query (w : HashLend P HashQ.query ↪ W) {c₁ : Unit → ProbOracleComp (HashPorts P W) α}
      {c₂ : Unit → ProbOracleComp (HashPorts P W) β} (h : ∀ y, UpToExtract R (c₁ y) (c₂ y)) :
      UpToExtract R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.query, w⟩)) c₁)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.query, w⟩)) c₂)
  /-- The same read. -/
  | read (p : P.Packet) (e : HashLend P (HashQ.read p) ↪ W)
      {c₁ : BitVec P.wb → ProbOracleComp (HashPorts P W) α}
      {c₂ : BitVec P.wb → ProbOracleComp (HashPorts P W) β} (h : ∀ y, UpToExtract R (c₁ y) (c₂ y)) :
      UpToExtract R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.read p, e⟩)) c₁)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.read p, e⟩)) c₂)
  /-- The same extraction, with continuations related on any two replies. -/
  | extract (t : BitVec P.wb) (e : HashLend P (HashQ.extract t) ↪ W)
      {c₁ : Option P.Packet → ProbOracleComp (HashPorts P W) α}
      {c₂ : Option P.Packet → ProbOracleComp (HashPorts P W) β}
      (h : ∀ y y', UpToExtract R (c₁ y) (c₂ y')) :
      UpToExtract R (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.extract t, e⟩)) c₁)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨HashQ.extract t, e⟩)) c₂)

/-- **Renaming the wires** of both programs keeps them equal up to `extract`. -/
theorem UpToExtract.simulate_wireMap {V V' α β : Type} (f : V ↪ V') {R : α → β → Prop}
    {p₁ : ProbOracleComp (HashPorts P V) α} {p₂ : ProbOracleComp (HashPorts P V) β}
    (h : UpToExtract R p₁ p₂) :
    UpToExtract R (ProbOracleComp.simulate (wireMap f) p₁)
      (ProbOracleComp.simulate (wireMap f) p₂) := by
  induction h with
  | pure hab => exact .pure hab
  | sample k _ ih => exact .sample k ih
  | op op _ ih => exact .op (op.map f) ih
  | query w _ ih => exact .query (w.trans f) ih
  | read p e _ ih => exact .read p (e.trans f) ih
  | extract t e _ ih => exact .extract t (e.trans f) ih

/-- A port call of the program runs the activation with its wires resolved, then the rest. -/
theorem host_runFrom_port_liftBind {O ιE : Type} {LE Rp : ιE → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp) {WZ β : Type} (q : ιE)
    (l : LE q ↪ WZ) (cont : Rp q → ProbOracleComp (QPorts WZ LE Rp) β) (s : M.State) :
    (M.host WZ).runFrom (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr ⟨q, l⟩)) cont) s =
      ProbOracleComp.simulate (wireMap (resolve l)) ((M.handle q).run s) >>= fun x =>
        (M.host WZ).runFrom (cont x.1) x.2 := by
  change (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE Rp))
    (Sum.inr (Sum.inr ⟨q, l⟩)) >>= cont) s = _
  rw [Machine.runFrom_bind]
  exact congrArg (· >>= fun x => (M.host WZ).runFrom (cont x.1) x.2)
    ((M.host WZ).runFrom_query (.inr ⟨q, l⟩) s)

variable {O : Type} (H : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
  (OraclePort.Lend (X := P.Packet) (n := P.wb) (bits P.Packet)) OraclePort.Reply)

/-- **Programs equal up to `extract`, run against the full and the blind adapter, are in
lockstep**, with related results and equal final states of `H`. -/
theorem lockstep_runFrom_hashOf {V α β : Type} {R : α → β → Prop}
    {p₁ : ProbOracleComp (HashPorts P V) α} {p₂ : ProbOracleComp (HashPorts P V) β}
    (h : UpToExtract R p₁ p₂) (b : H.State) :
    Lockstep (fun x y => R x.1 y.1 ∧ x.2 = y.2) (((hashOf H).host V).runFrom p₁ b)
      (((hashOfBlind (forget H)).host V).runFrom p₂ b) := by
  induction h generalizing b with
  | pure hab => exact .pure ⟨hab, rfl⟩
  | sample k _ ih => exact .liftBind (Sum.inl k) fun i => ih i b
  | op op _ ih =>
    exact .liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun y => ih y b
  | @query w c₁ c₂ _ ih =>
    rw [host_runFrom_port_liftBind]
    erw [host_runFrom_port_liftBind]
    have hact : Lockstep (fun x y => x = y) (((hashOf H).handle HashQ.query).run b)
        (((hashOfBlind (forget H)).handle HashQ.query).run b) :=
      Lockstep.map (Lockstep.map_right (Lockstep.refl (fun _ => by rfl) _))
    refine Lockstep.bind (hact.simulate _) fun x y hxy => ?_
    subst hxy
    exact ih x.1 x.2
  | @read p e c₁ c₂ _ ih =>
    rw [host_runFrom_port_liftBind]
    erw [host_runFrom_port_liftBind]
    have hact : Lockstep (fun x y => x = y) (((hashOf H).handle (HashQ.read p)).run b)
        (((hashOfBlind (forget H)).handle (HashQ.read p)).run b) :=
      Lockstep.map (Lockstep.map_right (Lockstep.refl (fun _ => by rfl) _))
    refine Lockstep.bind (hact.simulate _) fun x y hxy => ?_
    subst hxy
    exact ih x.1 x.2
  | @extract t e c₁ c₂ _ ih =>
    rw [host_runFrom_port_liftBind]
    erw [host_runFrom_port_liftBind]
    have hact : Lockstep (fun x y => x.2 = y.2) (((hashOf H).handle (HashQ.extract t)).run b)
        (((hashOfBlind (forget H)).handle (HashQ.extract t)).run b) :=
      Lockstep.map (Lockstep.map_right (Lockstep.refl (fun _ => by rfl) _))
    refine Lockstep.bind (hact.simulate _) fun x y hxy => ?_
    rw [← hxy]
    exact ih x.1 y.1 x.2

variable {OA ιE : Type} {LE : ιE → Type} {E : ιE → Type}

/-- **One activation of the full and the blind composite are in lockstep**, from states whose outer
parts have the same `g` and whose oracle parts are equal: the same reply, the same `g`, the same
oracle state. -/
theorem lockstep_comp_handle (M : QMachine OA (HashLend P) (HashSpec P) LE E) {τ : Type}
    (g : M.State → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      ((M.handle q).run s) ((M.handle q).run s'))
    (q : ιE) (s₁ s₂ : M.State) (hs : g s₁ = g s₂) (b : H.State) :
    Lockstep (fun x y => x.1 = y.1 ∧ (g x.2.1 = g y.2.1 ∧ x.2.2 = y.2.2))
      (((M.comp (hashOf H)).handle q).run (s₁, b))
      (((M.comp (hashOfBlind (forget H))).handle q).run (s₂, b)) := by
  rw [QMachine.comp_handle_run, QMachine.comp_handle_run]
  refine Lockstep.simulate _ (Lockstep.map ?_)
  refine Lockstep.mono ?_ (lockstep_runFrom_hashOf H ((hM q s₁ s₂ hs).simulate_wireMap _) b)
  rintro ⟨⟨r₁, t₁⟩, b₁⟩ ⟨⟨r₂, t₂⟩, b₂⟩ ⟨⟨hr, ht⟩, hb⟩
  exact ⟨hr, ht, hb⟩

variable [Wires O] [Wires OA] {WZ α : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The erase lemma**: if the extract reply only reaches the ghost fields of `M` (those that `g`
forgets), the full and the blind composite have the same joint law of the output, `g` of `M`'s
final state, and the oracle's final state, for every oracle `H`, program and start state. -/
theorem runState_erase (M : QMachine OA (HashLend P) (HashSpec P) LE E) {τ : Type}
    (g : M.State → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      ((M.handle q).run s) ((M.handle q).run s'))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((M.comp (hashOf H)).runState Z ρ).map (fun x => (x.1, g x.2.1, x.2.2)) =
      ((M.comp (hashOfBlind (forget H))).runState Z ρ).map (fun x => (x.1, g x.2.1, x.2.2)) := by
  refine runState_map_eq_of_lockstep (M.comp (hashOf H)) (M.comp (hashOfBlind (forget H)))
    (fun s₁ s₂ => g s₁.1 = g s₂.1 ∧ s₁.2 = s₂.2) (fun s => (g s.1, s.2)) (fun s => (g s.1, s.2))
    (fun s₁ s₂ h => by rw [h.1, h.2]) ?_ ?_ Z ρ
  · rintro q ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ ⟨hs, hb⟩
    dsimp only at hs hb
    subst hb
    exact lockstep_comp_handle H M g hM q s₁ s₂ hs b₁
  · refine ⟨(M.comp (hashOf H)).init.eval.map fun s => (s, s), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact ⟨rfl, rfl⟩
    · rw [PMF.map_comp]
      exact (PMF.map_id _).symm
    · rw [PMF.map_comp]
      exact (PMF.map_id _).symm

/-- **The exact steps 4b and 8b**: under the same hypothesis, the full and the blind composite
have the same output law. -/
theorem run_erase (M : QMachine OA (HashLend P) (HashSpec P) LE E) {τ : Type}
    (g : M.State → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      ((M.handle q).run s) ((M.handle q).run s'))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.comp (hashOf H)).run Z ρ = (M.comp (hashOfBlind (forget H))).run Z ρ := by
  rw [QMachine.run_eq_map_runState, QMachine.run_eq_map_runState]
  calc ((M.comp (hashOf H)).runState Z ρ).map Prod.fst
      = (((M.comp (hashOf H)).runState Z ρ).map fun x => (x.1, g x.2.1, x.2.2)).map
          Prod.fst := by
        rw [PMF.map_comp]
        rfl
    _ = (((M.comp (hashOfBlind (forget H))).runState Z ρ).map
          fun x => (x.1, g x.2.1, x.2.2)).map Prod.fst :=
        congrArg _ (runState_erase H M g hM Z ρ)
    _ = ((M.comp (hashOfBlind (forget H))).runState Z ρ).map Prod.fst := by
        rw [PMF.map_comp]
        rfl

/-- **E2 for the full composite**: under the erase hypothesis, the full composite with the
extractable oracle ends with the oracle's `bad` raised with probability at most
`ε₂ = extractErr₂ P.wb q r`, where `q` and `r` bound the packet-hash calls and reads of the link. -/
theorem succProbability_hashBook_bad_le_full (M : QMachine OA (HashLend P) (HashSpec P) LE E)
    {τ : Type} (g : M.State → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      ((M.handle q).run s) ((M.handle q).run s'))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) {q r : ℕ}
    (hq : OracleComp.IsCostBounded (portCost hashCost) ((M.host WZ).link Z) q)
    (hr : OracleComp.IsCostBounded (portCost hashReadCost) ((M.host WZ).link Z) r) :
    Game.succProbability ((((M.comp (hashOf (extractableHash P))).runState Z ρ).map
      fun x => (hashBook x.2).bad)) ≤ extractErr₂ P.wb q r := by
  have h' : ((M.comp (hashOf (extractableHash P))).runState Z ρ).map
        (fun x => (hashBook x.2).bad) =
      ((M.comp (hashOfBlind (forget (extractableHash P)))).runState Z ρ).map
        (fun x => (hashBook x.2).bad) :=
    calc ((M.comp (hashOf (extractableHash P))).runState Z ρ).map (fun x => (hashBook x.2).bad)
        = (((M.comp (hashOf (extractableHash P))).runState Z ρ).map
            fun x => (x.1, g x.2.1, x.2.2)).map fun y => y.2.2.bad := by
          rw [PMF.map_comp]
          rfl
      _ = (((M.comp (hashOfBlind (forget (extractableHash P)))).runState Z ρ).map
            fun x => (x.1, g x.2.1, x.2.2)).map fun y => y.2.2.bad :=
          congrArg _ (runState_erase (extractableHash P) M g hM Z ρ)
      _ = ((M.comp (hashOfBlind (forget (extractableHash P)))).runState Z ρ).map
            (fun x => (hashBook x.2).bad) := by
          rw [PMF.map_comp]
          rfl
  rw [h']
  exact succProbability_hashBook_bad_le M Z ρ hq hr

end UpToExtract

end EchoOT.BatchOTq.Sender.Bridge
