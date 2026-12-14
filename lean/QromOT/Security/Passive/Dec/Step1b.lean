module

public import QromOT.Security.Passive.Pilot

/-!
# Step 1b of the passive chain: the receiver's output is `select msgs σ`

`PCfg.h1` and `PCfg.h1b` differ only in `sel`: under `h1b` the receiver's output pads are dropped
(`rPad = none`) and its output on flight 6 is `select msgs σ`; under `h1` it is `Y j σⱼ + r j` with
`r j = T.out ζ j (π yⱼ) yⱼ`. The step is exact, by `run_eq_of_map_on` with the map `dropR`
(`eagerOf h1b d = dropR (eagerOf h1 d)`, by `rfl`) on the reachable-state invariant `InvB`
(p0-layout §8):

* the slots are filled, `rPad = some r`, `corr = some c`, `pad = some O`, with `O j cⱼ = r j`
  (initially by `honest_check`: `cⱼ = π yⱼ` and `λ_{π yⱼ}((B r)ⱼ) = yⱼ`);
* the receiver's last flight after flight 5 is `(ab, σ + c)` (`RShape`), and the sender's flight 6
  is `M j h + O j (h + uⱼ)` for its pairs `M` and the receiver's flight 5 `(_, u)` (`SShape`).

Then at the output `Y j σⱼ + r j = M j σⱼ + O j cⱼ + r j = M j σⱼ`, by `σⱼ + (σⱼ + cⱼ) = cⱼ` and
`m + m = 0` in `P.M`. Every other activation does not read `rPad`; under the invariant every
classical activation is a point mass (`drawOpt` of a filled slot).

## Main results

* `netC_dropR`, `inputP_dropR`, `step1b_step`, `invB_eagerOf_h1`.
* `step1bP`: `(POuter … h1).run Y ρ = (POuter … h1b).run Y ρ`.
* `step1bP_env`: the same in the environment form of `PassiveCase`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Dec

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-- The state with the receiver's output pads dropped: the output is `select msgs σ`. -/
def dropR (s : PSt P) : PSt P := { s with e := { s.e with rPad := none } }

/-- The receiver's last flight in each phase; after flight 5 it is `(ab, σ + c)`. -/
@[reducible] def RShape (ab : P.OutSeed) (c : Fin P.n → ZMod 2) (σ : Option P.Choice) :
    RPh P → Option (Flight P) → Prop
  | .start, out => out = none
  | .wait2, out => ∃ x, out = some (.f1 x)
  | .wait4, out => ∃ x, out = some (.f3 x)
  | .wait6, out => ∃ σ', σ = some σ' ∧ out = some (.f5 (ab, fun j => σ' j + c j))
  | .done _, out => ∃ σ', σ = some σ' ∧ out = some (.f5 (ab, fun j => σ' j + c j))
  | .aborted, out => ∃ x, out = some (.f3 x)

/-- The sender's last flight in each phase; after flight 6 it is `M j h + O j (h + uⱼ)` for the
pairs `M` and the receiver's flight 5 `(_, u)`. -/
@[reducible] def SShape (O : Fin P.n → ZMod 2 → P.M) (msgs : Option P.Pairs)
    (rout : Option (Flight P)) : SPh → Option (Flight P) → Prop
  | .wait1, out => out = none
  | .wait3, out => ∃ x, out = some (.f2 x)
  | .wait5, out => ∃ x, out = some (.f4 x)
  | .done, out => ∃ M x ζ, msgs = some M ∧ rout = some (.f5 x) ∧
      out = some (.f6 (ζ, fun j h => M j h + O j (h + x.2 j)))

/-- **The invariant of step 1b**: the output pads, the correction and the flight-6 pads are filled,
with `O j cⱼ = r j` (the receiver's pad is the sender's pad at its slot), and the last flights are
those of the phases. -/
def InvB (s : PSt P) : Prop :=
  ∃ r c O, s.e.rPad = some r ∧ s.corr = some c ∧ s.pad = some O ∧ (∀ j, O j (c j) = r j) ∧
    RShape s.e.ab c s.σ s.rph s.rout ∧ SShape O s.msgs s.rout s.sph s.sout

/-- **Step 1b, classical activations**: on the invariant, `netC` is a point mass, the same from
`dropR s` with the final state dropped likewise, and keeps the invariant. The one activation that
reads the output pads is the output on flight 6: there `Y j σⱼ + r j = M j σⱼ`, since `uⱼ = σⱼ + cⱼ`
and `O j cⱼ = r j`. -/
theorem netC_dropR (q : NetQ P) (s : PSt P) (hs : InvB s) :
    ∃ v, netC q s = pure v ∧ netC q (dropR s) = pure (v.1, dropR v.2) ∧ InvB v.2 := by
  obtain ⟨⟨T, Hb, f1, L, h, ρ, tg, acc, ab, ζ, rPad⟩, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  obtain ⟨r, c, O, hr, hc, hO, hOr, hR, hS⟩ := hs
  dsimp only at hr hc hO hR hS
  subst hr hc hO
  rcases q with i | i | ⟨i, m⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · -- `deliver 0`: the sender processes the receiver's last flight
      cases rout with
      | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
      | some m =>
        cases sph with
        | wait1 =>
          cases m with
          | f1 x => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, _, rfl⟩
          | f2 _ | f3 _ | f4 _ | f5 _ | f6 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | wait3 =>
          cases m with
          | f3 x => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, _, rfl⟩
          | f1 _ | f2 _ | f4 _ | f5 _ | f6 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | wait5 =>
          cases m with
          | f5 x =>
            cases msgs with
            | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
            | some M => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, M, x, ζ, rfl, rfl, rfl⟩
          | f1 _ | f2 _ | f3 _ | f4 _ | f6 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | done => cases m <;> exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
    · -- `deliver 1`: the receiver starts, or processes the sender's last flight
      cases rph with
      | start =>
        subst hR
        have hS' : SShape O msgs (some (.f1 f1)) sph sout := by
          cases sph with
          | done =>
            obtain ⟨M, x, ζ', -, hx, -⟩ := hS
            cases hx
          | wait1 | wait3 | wait5 => exact hS
        exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, ⟨_, rfl⟩, hS'⟩
      | wait2 =>
        obtain ⟨x, rfl⟩ := id hR
        cases sout with
        | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | some m =>
          cases m with
          | f2 y =>
            have hS' : SShape O msgs (some (.f3 ρ)) sph (some (.f2 y)) := by
              cases sph with
              | done =>
                obtain ⟨M, y, ζ', -, hy, -⟩ := hS
                cases hy
              | wait1 | wait3 | wait5 => exact hS
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, ⟨_, rfl⟩, hS'⟩
          | f1 _ | f3 _ | f4 _ | f5 _ | f6 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
      | wait4 =>
        obtain ⟨x, rfl⟩ := id hR
        cases sout with
        | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | some m =>
          cases m with
          | f4 y =>
            cases σ with
            | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
            | some σ =>
              cases acc with
              | false => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
              | true =>
                have hS' : SShape O msgs (some (.f5 (ab, fun j => σ j + c j))) sph
                    (some (.f4 y)) := by
                  cases sph with
                  | done =>
                    obtain ⟨M, z, ζ', -, hz, -⟩ := hS
                    cases hz
                  | wait1 | wait3 | wait5 => exact hS
                exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, ⟨σ, rfl, rfl⟩, hS'⟩
          | f1 _ | f2 _ | f3 _ | f5 _ | f6 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
      | wait6 =>
        obtain ⟨σ', rfl, rfl⟩ := id hR
        cases sout with
        | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | some m =>
          cases m with
          | f6 y =>
            obtain ⟨ζ', Y⟩ := y
            cases sph with
            | wait1 => cases hS
            | wait3 =>
              obtain ⟨_, h'⟩ := hS
              cases h'
            | wait5 =>
              obtain ⟨_, h'⟩ := hS
              cases h'
            | done =>
              obtain ⟨M, x, ζ'', rfl, hx, hY⟩ := id hS
              cases hx
              cases hY
              have hsel : select M σ' =
                  fun j => (M j (σ' j) + O j (σ' j + (σ' j + c j))) + r j := by
                funext j
                rw [zmod2_add_add, hOr, add_assoc, add_self_eq_zero_of_zmod2, add_zero]
                rfl
              refine ⟨_, rfl, ?_, r, c, O, rfl, rfl, rfl, hOr, ⟨σ', rfl, rfl⟩, hS⟩
              show pure (none, _) = pure (none, _)
              rw [hsel]
              rfl
          | f1 _ | f2 _ | f3 _ | f4 _ | f5 _ =>
            exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
      | done o =>
        cases sout with
        | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | some m => cases m <;> exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
      | aborted =>
        cases sout with
        | none => exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
        | some m => cases m <;> exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
  · exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
  · exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
  · exact ⟨_, rfl, rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩

/-- **Step 1b, party inputs**: `inputP` does not read the output pads, and keeps the invariant
(the write-once inputs are present in the phases that need them). -/
theorem inputP_dropR (i : Fin 2) (x : BatchInput P) (s : PSt P) (hs : InvB s) :
    inputP i x (dropR s) = ((inputP i x s).1, dropR (inputP i x s).2) ∧ InvB (inputP i x s).2 := by
  obtain ⟨⟨T, Hb, f1, L, h, ρ, tg, acc, ab, ζ, rPad⟩, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  obtain ⟨r, c, O, hr, hc, hO, hOr, hR, hS⟩ := hs
  dsimp only at hr hc hO hR hS
  subst hr hc hO
  rcases fin_two_cases i with rfl | rfl
  · cases x with
    | send M =>
      cases msgs with
      | none =>
        have hS' : SShape O (some M) rout sph sout := by
          cases sph with
          | done =>
            obtain ⟨M', y, ζ', hM, -⟩ := hS
            cases hM
          | wait1 | wait3 | wait5 => exact hS
        exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS'⟩
      | some M' => exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
    | choose _ | query => exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
  · cases x with
    | choose σ₁ =>
      cases σ with
      | none =>
        have hR' : RShape ab c (some σ₁) rph rout := by
          cases rph with
          | wait6 =>
            obtain ⟨σ', hσ, -⟩ := hR
            cases hσ
          | done o =>
            obtain ⟨σ', hσ, -⟩ := hR
            cases hσ
          | start | wait2 | wait4 | aborted => exact hR
        exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR', hS⟩
      | some σ' => exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩
    | query | send _ => exact ⟨rfl, r, c, O, rfl, rfl, rfl, hOr, hR, hS⟩

section Machines

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **Step 1b, every activation**: from a state of `POuter … h1` with the invariant, the activation
of `POuter … h1` is a program mapped into states with the invariant, and that of `POuter … h1b`
from `dropR s` is the same program, mapped likewise and then by `dropR`. -/
theorem step1b_step (q : PIdx P) (s : PSt P) (hs : InvB s) :
    ∃ (X : Type) (p : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P q)
      (fun _ : Empty => Empty) OracleSpec.empty) X) (g : X → RSpec P q × PSt P),
      (∀ x, InvB (g x).2) ∧ ((POuter P encS keyS H (PCfg.h1 P)).handle q).run s = g <$> p ∧
        ((POuter P encS keyS H (PCfg.h1b P)).handle q).run (dropR s) =
          (fun x => ((g x).1, dropR (g x).2)) <$> p := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · obtain ⟨h1, h2⟩ := inputP_dropR i x s hs
    refine ⟨Unit, pure (), fun _ => inputP i x s, fun _ => h2, rfl, ?_⟩
    show pure (inputP i x (dropR s)) = _
    rw [h1]
    rfl
  · exact ⟨Unit, pure (), fun _ => (.inl none, s), fun _ => hs, rfl, rfl⟩
  · rcases q with i | i | ⟨i, m⟩ | cq
    · obtain ⟨v, h1, h2, h3⟩ := netC_dropR (.deliver i) s hs
      refine ⟨Unit, pure (), fun _ => (.inr v.1, v.2), fun _ => h3, ?_, ?_⟩
      · show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.deliver i) s) = _
        rw [h1]
        rfl
      · show (fun r => (Sum.inr r.1, r.2)) <$>
          ProbOracleComp.sample (netC (.deliver i) (dropR s)) = _
        rw [h2]
        rfl
    · obtain ⟨v, h1, h2, h3⟩ := netC_dropR (.read i) s hs
      refine ⟨Unit, pure (), fun _ => (.inr v.1, v.2), fun _ => h3, ?_, ?_⟩
      · show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.read i) s) = _
        rw [h1]
        rfl
      · show (fun r => (Sum.inr r.1, r.2)) <$>
          ProbOracleComp.sample (netC (.read i) (dropR s)) = _
        rw [h2]
        rfl
    · obtain ⟨v, h1, h2, h3⟩ := netC_dropR (.inject i m) s hs
      refine ⟨Unit, pure (), fun _ => (.inr v.1, v.2), fun _ => h3, ?_, ?_⟩
      · show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.inject i m) s) = _
        rw [h1]
        rfl
      · show (fun r => (Sum.inr r.1, r.2)) <$>
          ProbOracleComp.sample (netC (.inject i m) (dropR s)) = _
        rw [h2]
        rfl
    · cases cq with
      | mainQuery =>
        refine ⟨_, ProbOracleComp.query
          (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
            (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl (mainGateOp P s.e.T Function.Embedding.inr)), fun _ => (.inr none, s), fun _ => hs,
          ?_, ?_⟩
        · rw [map_eq_bind_pure_comp]
          rfl
        · rw [map_eq_bind_pure_comp]
          rfl
      | bindQuery =>
        refine ⟨_, ProbOracleComp.query
          (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
            (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl (bindGateOp P s.e.Hb Function.Embedding.inr)), fun _ => (.inr none, s), fun _ => hs,
          ?_, ?_⟩
        · rw [map_eq_bind_pure_comp]
          rfl
        · rw [map_eq_bind_pure_comp]
          rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- The initial states of `h1` have the invariant: the receiver's pad is the sender's flight-6 pad
at the slot `cⱼ = π yⱼ` of its label `yⱼ = (B lab)ⱼ` (`honest_check`). -/
theorem invB_eagerOf_h1 (d : Draws P H) : InvB (eagerOf H (PCfg.h1 P) d) := by
  refine ⟨_, _, _, rfl, rfl, rfl, fun j => ?_, rfl, rfl⟩
  show (d.table (PCfg.h1 P)).out d.sc.ζ j _ (lam P.π (Sender.delta (d.table (PCfg.h1 P)) d.sc d.ρ)
      (P.π (mix (P.outRow d.ab j) (trueLabels d.sc d.b
        (Sender.delta (d.table (PCfg.h1 P)) d.sc d.ρ)))) (mix (P.outRow d.ab j) d.sc.r)) = _
  rw [honest_check P.π (pi_delta _ d.sc d.ρ) (P.outRow d.ab j) d.sc.r d.b
    (x := mix (P.outRow d.ab j) (trueLabels d.sc d.b
      (Sender.delta (d.table (PCfg.h1 P)) d.sc d.ρ))) rfl]
  rfl

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 1b** (`h1 → h1b`, exact): the receiver's output through its pads and the output
`select msgs σ` give every program the same law. -/
theorem step1bP (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h1 P)).run Y ρ = (POuter P encS keyS H (PCfg.h1b P)).run Y ρ := by
  refine (run_eq_of_map_on (POuter P encS keyS H (PCfg.h1b P))
    (POuter P encS keyS H (PCfg.h1 P)) InvB dropR (step1b_step encS keyS H) ?_ ?_ Y ρ).symm
  · show (init₀ P encS keyS H (PCfg.h1b P)).eval = (init₀ P encS keyS H (PCfg.h1 P)).eval.map dropR
    rw [init₀_eval, init₀_eval, PMF.map_comp]
    rfl
  · intro s hs
    change s ∈ (init₀ P encS keyS H (PCfg.h1 P)).eval.support at hs
    rw [init₀_eval, PMF.support_map] at hs
    obtain ⟨d, -, rfl⟩ := hs
    exact invB_eagerOf_h1 H d

/-- **Step 1b in the environment form of `PassiveCase`.** -/
theorem step1bP_env {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h1 P))).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h1b P))).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => step1bP encS keyS H Y σ) Z ρ

end Machines

end QromOT.BatchOTq.Passive.Dec
