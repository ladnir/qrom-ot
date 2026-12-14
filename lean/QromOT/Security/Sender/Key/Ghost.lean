module

public import QromOT.Security.Sender.Key.Red

/-!
# The ghosts of hybrids 2 and 3

With the honest back end, the hybrid's replies and its non-ghost state do not depend on four
fields of the core: the opposite keys `K` (read only when the flight-1 programming is pending), the
key coins of the opposite branches (read only by the flags), and the flags `flag₁`, `flag₂`
(written, never read). `eraseCore` forgets them, on a core whose programming is done (`prog =
false`) and whose raw choice `b` is drawn; elsewhere it is the identity.

The reduction `R0` cannot know the coins behind a real challenge key, so its core and hybrid 3's
differ in these fields; the identifications of step 3 relate the two machines by equality after
`eraseCore` (`Key/Step.lean`).

## Main definitions

* `eraseCore`, `eraseS`, `eraseR`.

## Main results

* `eraseCore_idem`.
* `flatCore_erase`: with the honest back end, an activation of `flatCore` from a state and from its
  erasure are the same program after erasing the final states.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Key

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### Erasure -/

/-- **Forget the ghosts**: on a core with the programming done and `b` drawn, the opposite keys
become `none`, the coins of the opposite branches become those of the chosen branch, and the
flags are lowered. Elsewhere, the identity. -/
def eraseCore (c : Core P) : Core P :=
  match c.prog, c.b with
  | false, some b =>
    { c with K := none, k := fun ia => c.k (ia.1, b ia.1), flag₁ := false, flag₂ := false }
  | _, _ => c

/-- Erasure of a flat state. -/
def eraseS (s : Core P × P.BindTable) : Core P × P.BindTable := (eraseCore s.1, s.2)

/-- Erasure of the core of an outcome. -/
def eraseR {α : Type} (r : α × Core P) : α × Core P := (r.1, eraseCore r.2)

/-- Erasure is idempotent. -/
theorem eraseCore_idem (c : Core P) : eraseCore (eraseCore c) = eraseCore c := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
      <;>
    rfl

theorem eraseS_idem (s : Core P × P.BindTable) : eraseS (eraseS s) = eraseS s := by
  simp only [eraseS, eraseCore_idem]

/-! ### Programs -/

/-- A map of a bind ending in `pure` is one bind (by induction on the program). -/
private theorem map_bind_pure {Q : Type} {spec : Q → Type} {α β γ : Type} (f : β → γ)
    (g : α → β) (x : OracleComp spec α) :
    f <$> (x >>= fun a => pure (g a)) = x >>= fun a => pure (f (g a)) := by
  induction x with
  | pure a => rfl
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

/-- Two maps are one (by induction on the program). -/
private theorem map_map' {Q : Type} {spec : Q → Type} {α β γ : Type} (f : α → β) (g : β → γ)
    (x : OracleComp spec α) : g <$> (f <$> x) = (fun a => g (f a)) <$> x := by
  induction x with
  | pure a => rfl
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

/-! ### The activations -/

/-- Flight 1. -/
theorem front1_erase (c : Core P) : eraseR (front1 c) = eraseR (front1 (eraseCore c)) := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
      <;>
    rfl

/-- Flight 3. -/
theorem front3_erase [Nonempty P.Table] (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    eraseR <$> front3 c h e = eraseR <$> front3 (eraseCore c) h e := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
  all_goals first
    | rfl
    | (unfold front3; erw [map_bind_pure, map_bind_pure]; rfl)

/-- The honest back end, on two cores that agree up to the ghosts. -/
theorem honestDecide_erase (c₁ c₂ : Core P) (rc : RecvCoins P) (cons : Bool) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) (hT : c₁.T = c₂.T) (heS : c₁.eS = c₂.eS)
    (hE : ∀ ph out, eraseCore { c₁ with phase := ph, out := out } =
      eraseCore { c₂ with phase := ph, out := out })
    (hE' : ∀ ph, eraseCore { c₁ with phase := ph } = eraseCore { c₂ with phase := ph })
    (hE'' : eraseCore c₁ = eraseCore c₂) :
    eraseR (honestDecide c₁ rc cons h f4 σ y) = eraseR (honestDecide c₂ rc cons h f4 σ y) := by
  unfold honestDecide
  have h₂ : honestState c₂.T rc cons c₂.eS (some h) (some f4) y =
      honestState c₁.T rc cons c₁.eS (some h) (some f4) y := by
    rw [hT, heS]
  rw [h₂]
  split
  · split
    · simp only [eraseR, hE]
    · simp only [eraseR, hE'']
  · simp only [eraseR, hE']

/-- The decision with the honest back end. -/
theorem decision_erase [Nonempty P.OutSeed] (scfg : SimConfig P) (cons : Bool) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    eraseR <$> decision scfg ⟨.honest, cons⟩ c h f4 σ y =
      eraseR <$> decision scfg ⟨.honest, cons⟩ (eraseCore c) h f4 σ y := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
  all_goals first
    | rfl
    | (unfold decision
       erw [map_bind_pure, map_bind_pure]
       refine congrArg _ (funext fun ab' => congrArg pure ?_)
       exact honestDecide_erase _ _ _ cons h f4 σ y rfl rfl (fun _ _ => rfl) (fun _ => rfl) rfl)

/-- Flight 6. -/
theorem flight6Core_erase (c : Core P) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    eraseR (flight6Core c lab σ f6) = eraseR (flight6Core (eraseCore c) lab σ f6) := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
  all_goals first
    | rfl
    | (rcases fin with _ | fin
       · rcases ab with _ | ab
         · rfl
         · dsimp only [flight6Core, eraseCore, Core.sc, SimCoins.recv]
           split <;> rfl
       · rfl)

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (cons : Bool)

/-- The receiver's processing of a flight. -/
theorem recvStep_erase (c : Core P) (m : Flight P) (a : HAns P) :
    eraseR <$> recvStep scfg ⟨.honest, cons⟩ c m a =
      eraseR <$> recvStep scfg ⟨.honest, cons⟩ (eraseCore c) m a := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
  all_goals first
    | rfl
    | (cases ph <;> cases m <;> first
        | rfl
        | exact front3_erase _ _ _
        | (cases σ' <;> first
            | rfl
            | exact decision_erase scfg cons _ _ _ _ _
            | exact congrArg (fun x => (pure x : ProbComp _)) (flight6Core_erase _ _ _ _)))

/-- A classical network activation. -/
theorem netStepC_erase (c : Core P) (q : NetQ P) (a : HAns P) :
    eraseR <$> netStepC scfg ⟨.honest, cons⟩ c q a =
      eraseR <$> netStepC scfg ⟨.honest, cons⟩ (eraseCore c) q a := by
  obtain ⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩ := c
  all_goals first
    | rfl
    | (cases q with
        | deliver i =>
          by_cases hi : i = 1
          · simp only [netStepC, hi, ↓reduceIte]
            cases ph
            · exact congrArg (fun x => (pure x : ProbComp _)) (front1_erase _)
            all_goals
              cases sOut
              · rfl
              · exact recvStep_erase scfg cons _ _ _
          · simp only [netStepC, hi, ↓reduceIte]
            rfl
        | read i => rfl
        | inject i m =>
          by_cases hi : i = 0
          · simp only [netStepC, hi, ↓reduceIte]
            exact recvStep_erase scfg cons _ _ _
          · simp only [netStepC, hi, ↓reduceIte]
            rfl
        | ro x => rfl)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The sample of a classical activation, erased. -/
private theorem map_sample_erase {Q : Type} {spec : Q → Type} {α β : Type}
    (g : α × Core P → β) (X : ProbComp (α × Core P)) :
    (fun r => g (eraseR r)) <$> ProbOracleComp.sample (spec := spec) X =
      g <$> ProbOracleComp.sample (eraseR <$> X) := by
  rw [ProbOracleComp.sample_map, map_map']

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- Two classical activations that agree after erasure, sampled and erased. -/
private theorem sample_congr_erase {Q : Type} {spec : Q → Type} {α β : Type}
    (g : α × Core P → β) {X X' : ProbComp (α × Core P)} (h : eraseR <$> X = eraseR <$> X') :
    (fun r => g (eraseR r)) <$> ProbOracleComp.sample (spec := spec) X =
      (fun r => g (eraseR r)) <$> ProbOracleComp.sample (spec := spec) X' := by
  rw [map_sample_erase, map_sample_erase, h]

/-- **The ghosts are invisible**: with the honest back end, an activation of `flatCore` from a
state and from its erasure are the same program once the final states are erased. -/
theorem flatCore_erase (q : RIdx P) (s : Core P × P.BindTable) :
    (fun x => (x.1, eraseS x.2)) <$> (flatCore P scfg ⟨.honest, cons⟩ q).run s =
      (fun x => (x.1, eraseS x.2)) <$> (flatCore P scfg ⟨.honest, cons⟩ q).run (eraseS s) := by
  obtain ⟨⟨T, _ | _, vS, n, _ | b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, f₁, f₂, fin⟩,
    Hb⟩ := s
  all_goals first
    | rfl
    | (rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
       · by_cases hi : i = 0
         · simp only [flatCore, StateT.run, hi, ↓reduceIte]
           rfl
         · simp only [flatCore, StateT.run, hi, ↓reduceIte]
           rcases x with σ | _ | _ <;> rcases σ' with _ | _ <;> rfl
       · rfl
       · rcases q with i | i | ⟨i, m⟩ | q
         rotate_left 3
         · cases q <;> (simp only [flatCore, StateT.run]; rfl)
         all_goals
           simp only [flatCore, StateT.run]
           erw [map_map']
         all_goals
           erw [map_map']
           exact sample_congr_erase (fun r => (Sum.inr r.1, (r.2, Hb)))
               (netStepC_erase scfg cons _ _ _))

end QromOT.BatchOTq.Sender.Key
