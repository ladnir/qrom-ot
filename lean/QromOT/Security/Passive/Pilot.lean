module

public import QromOT.Security.Passive.Outer
public import QromOT.Security.Passive.World
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Probability.PMF.Event
public import QromOT.Algebra.Passive.Steps
public import QromOT.Algebra.Label
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Pilots of the passive chain: steps 0b, 1 and the shape of step 5

## (a) Step 0b: the eager content against `π`'s activations

`ofW` maps a state of the flat real world `W₀P` to a state of `POuter₀`: the eager content computed
from the coins and the tables of `W₀P` (`eagerW`), the correction and the flight-6 pads from the
receiver's labels and the table, and the phases, inputs and last flights copied. On the invariant
`InvW` (the last flights and the payloads of the phases are the honest ones, `InvRW`, `InvSW`),
every activation of `POuter₀` from `ofW s` is the activation of `W₀P` from `s` with its final state
mapped by `ofW`, for every port in every phase: before and after each release, repeated `deliver`s,
`read`s and `inject`s (`netC_ofW`, `inputP_ofW`, `step0b_step`). So `step0b_of_init`: once the
initial laws agree (`(POuter … h0).init.eval = (W₀P …).init.eval.map ofW`, which P1 proves from the
cell programming), the two machines run every program alike. The initial states of `W₀P` satisfy the
invariant (`W₀P_init_inv`).

`run_eq_of_map_on` is the exact step used: `QMachine.run_eq_of_map` on an invariant.

## (b) Step 1 through G4

`PCfg.h0` and `PCfg.h1` differ only in `dec`. The draws where the receiver's decrypted labels are
the true labels `rᵢ + bᵢ Δ` (`¬ DecBad H d`) give the same state under both configurations, by the
format check (`HonestFormat`), the digest, and the tag checks (`honest_check`): `eagerOf_h0_h1`. So
the two hybrids are within the probability of `DecBad` (`step1_le`), and within `S.decFail` once
that probability is bounded by it (a hypothesis here).

## (c) The shape of step 5

`EmbRel κ`: one state `s` with the table `T₁ = s.e.T` on side B (`emb = false`), and on side A the
same state with the table `G n`, equal to `T₁` off cells `D n` that cover each address at most `κ`
times. `Step5Coupled κ` is `HandlerCoupled` of `POuter₀` along `EmbRel κ`, with energy constant
`2 √κ` and cost `mainCost P`. The classical activations
do not read the table (`netC_setT`, `inputP_setT`), so they reply alike and keep the relation; the
main-table gate is the one coupled query (`mainEnergy_cover` with `D n = hiddenCells …`).

## Main results

* `run_eq_of_map_on`: `QMachine.run_eq_of_map` on an invariant (a cslib candidate).
* `netC_ofW`, `inputP_ofW`, `step0b_step`, `W₀P_init_inv`, `step0b_of_init`,
  `exec_eq_POuter_h0_of_init`: step 0b, all but the initial laws.
* `accepts_of_labels`, `eagerOf_h0_h1`, `step1_le`, `step1_le_of`: step 1, all but
  `Pr[DecBad] ≤ S.decFail`.
* `setT`, `EmbRel`, `Step5Coupled`, `netC_setT`, `inputP_setT`: the statement of step 5's coupling.
-/

@[expose] public section

/-! ### An exact step by a map of states, on an invariant -/

namespace QromOT.BatchOTq.Passive

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {O ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **An exact step by a map of states, on an invariant.** If, from every state `s` of `M₂`
satisfying `Inv`, the activation of `M₂` is a program `p` mapped by `g` into states satisfying
`Inv`, and the activation of `M₁` from `f s` is the same program mapped by `g` followed by `f` on
the state, and `f` carries the initial law of `M₂` to that of `M₁`, whose support satisfies `Inv`,
then every program run against the two machines has the same law. -/
theorem run_eq_of_map_on (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Inv : M₂.State → Prop) (f : M₂.State → M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s → ∃ (X : Type)
      (p : ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty) X)
      (g : X → E q × M₂.State), (∀ x, Inv (g x).2) ∧ (M₂.handle q).run s = g <$> p ∧
        (M₁.handle q).run (f s) = (fun x => ((g x).1, f (g x).2)) <$> p)
    (init : M₁.init.eval = M₂.init.eval.map f) (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M₁.run Z ρ = M₂.run Z ρ := by
  refine QMachine.run_eq_of_rel M₁ M₂ (fun s₁ s₂ => s₁ = f s₂ ∧ Inv s₂) ?_ ?_ Z ρ
  · rintro q s₁ s₂ ⟨rfl, hs⟩ V β e k₁ k₂ hk
    obtain ⟨X, p, g, hg, h₂, h₁⟩ := step q s₂ hs
    rw [h₁, h₂, ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, bind_map_left,
      bind_map_left]
    exact bind_congr fun x => hk _ _ _ ⟨rfl, hg x⟩
  · refine ⟨M₂.init.eval.map fun s => (f s, s), ?_, ?_, ?_⟩
    · intro x hx
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨rfl, hinit s hs⟩
    · rw [init, PMF.map_comp]
      rfl
    · rw [PMF.map_comp]
      exact (PMF.map_id _).symm

end QromOT.BatchOTq.Passive

namespace QromOT.BatchOTq.Passive

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs Cslib
  Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-! ### (a) Step 0b -/


/-- The receiver's labels from the tables and the coins: its decryption of the honest packet. -/
def labC (T : P.Table) (rc : RecvCoins P) (sc : SendCoins P) : P.Row → P.L :=
  Receiver.labels T rc rc.ρ (Sender.packet T sc (Receiver.flight1 T rc))

/-- **The eager content of the honest run**, from the tables and the coins of both parties. -/
def eagerC (T : P.Table) (Hb : P.BindTable) (rc : RecvCoins P) (sc : SendCoins P) : Eager P :=
  ⟨T, Hb, Receiver.flight1 T rc, Sender.packet T sc (Receiver.flight1 T rc),
    Hb (Sender.packet T sc (Receiver.flight1 T rc)), rc.ρ, Sender.tags T sc rc.ρ,
    Receiver.accepts T Hb rc (Hb (Sender.packet T sc (Receiver.flight1 T rc)))
      (Sender.packet T sc (Receiver.flight1 T rc), Sender.tags T sc rc.ρ),
    rc.ab, sc.ζ, some (readPad T sc.ζ rc.ab (labC T rc sc))⟩

/-- The receiver's phase without payload. -/
def rphOf : RPhase P → RPh P
  | .start => .start
  | .wait2 => .wait2
  | .wait4 _ => .wait4
  | .wait6 _ => .wait6
  | .done o => .done o
  | .aborted => .aborted

/-- The sender's phase without payload. -/
def sphOf : SPhase P → SPh
  | .wait1 => .wait1
  | .wait3 _ => .wait3
  | .wait5 _ => .wait5
  | .done => .done

/-- **The state of `POuter₀` that a state of `W₀P` stands for**: the eager content of its coins
and tables, the correction and the flight-6 pads of the honest parties (the slots filled), and the
inputs, phases and last flights. -/
def ofW (s : W0PState P) : PSt P :=
  ⟨eagerC s.T s.Hb s.rcv.coins s.snd.coins,
    some (labCorr s.rcv.coins.ab (labC s.T s.rcv.coins s.snd.coins)),
    some (tablePad s.T s.snd.coins s.rcv.coins.ρ s.rcv.coins.ab), s.rcv.σ, s.snd.msgs,
    rphOf s.rcv.phase, sphOf s.snd.phase, s.rcv.out, s.snd.out⟩

/-- The receiver's part of the invariant: in each phase, its last flight and the phase's payload
are the honest ones. -/
@[reducible] def InvR (T : P.Table) (Hb : P.BindTable) (rc : RecvCoins P) (sc : SendCoins P) :
    RPhase P → Option (Flight P) → Prop
  | .start, out => out = none
  | .wait2, out => out = some (.f1 (eagerC T Hb rc sc).f1)
  | .wait4 h, out => h = (eagerC T Hb rc sc).h ∧ out = some (.f3 rc.ρ)
  | .wait6 lab, out => lab = labC T rc sc ∧ ∃ u, out = some (.f5 (rc.ab, u))
  | .done _, out => ∃ u, out = some (.f5 (rc.ab, u))
  | .aborted, out => out = some (.f3 rc.ρ)

/-- The sender's part of the invariant. -/
@[reducible] def InvS (T : P.Table) (Hb : P.BindTable) (rc : RecvCoins P) (sc : SendCoins P) :
    SPhase P → Option (Flight P) → Prop
  | .wait1, out => out = none
  | .wait3 L, out => L = (eagerC T Hb rc sc).L ∧ out = some (.f2 (eagerC T Hb rc sc).h)
  | .wait5 st, out =>
    st = (((eagerC T Hb rc sc).L, (eagerC T Hb rc sc).tg), Sender.delta T sc rc.ρ) ∧
      out = some (.f4 ((eagerC T Hb rc sc).L, (eagerC T Hb rc sc).tg))
  | .done, out => ∃ Y, out = some (.f6 (sc.ζ, Y))

/-- **The invariant of step 0b.** -/
abbrev InvW (s : W0PState P) : Prop :=
  InvR s.T s.Hb s.rcv.coins s.snd.coins s.rcv.phase s.rcv.out ∧
    InvS s.T s.Hb s.rcv.coins s.snd.coins s.snd.phase s.snd.out

section Flights

variable {T : P.Table} {Hb : P.BindTable} {rc : RecvCoins P} {sc : SendCoins P}

/-- A flight 1 the receiver sent is the honest one. -/
theorem InvR.f1 {ph : RPhase P} {out : Option (Flight P)} (h : InvR T Hb rc sc ph out)
    {x : P.Flight1} (hx : out = some (.f1 x)) : x = (eagerC T Hb rc sc).f1 := by
  subst hx
  cases ph with
  | wait2 => exact Flight.f1.inj (Option.some.inj h)
  | wait6 _ =>
    obtain ⟨u, hu⟩ := h.2
    cases hu
  | done _ =>
    obtain ⟨u, hu⟩ := h
    cases hu
  | start => cases h
  | wait4 _ => cases h.2
  | aborted => cases h

/-- A flight 3 the receiver sent is its seed. -/
theorem InvR.f3 {ph : RPhase P} {out : Option (Flight P)} (h : InvR T Hb rc sc ph out)
    {x : P.Flight3} (hx : out = some (.f3 x)) : x = rc.ρ := by
  subst hx
  cases ph with
  | wait4 _ => exact Flight.f3.inj (Option.some.inj h.2)
  | aborted => exact Flight.f3.inj (Option.some.inj h)
  | wait6 _ =>
    obtain ⟨u, hu⟩ := h.2
    cases hu
  | done _ =>
    obtain ⟨u, hu⟩ := h
    cases hu
  | start => cases h
  | wait2 => cases h

/-- A flight 5 the receiver sent carries its output-map seed. -/
theorem InvR.f5 {ph : RPhase P} {out : Option (Flight P)} (h : InvR T Hb rc sc ph out)
    {x : P.Flight5} (hx : out = some (.f5 x)) : x.1 = rc.ab := by
  subst hx
  cases ph with
  | wait6 lab =>
    obtain ⟨u, hu⟩ := h.2
    cases hu
    rfl
  | done o =>
    obtain ⟨u, hu⟩ := h
    cases hu
    rfl
  | start => cases h
  | wait2 => cases h
  | wait4 _ => cases h.2
  | aborted => cases h

/-- A flight 2 the sender sent is the honest digest. -/
theorem InvS.f2 {ph : SPhase P} {out : Option (Flight P)} (h : InvS T Hb rc sc ph out)
    {x : P.Flight2} (hx : out = some (.f2 x)) : x = (eagerC T Hb rc sc).h := by
  subst hx
  cases ph with
  | wait3 _ => exact Flight.f2.inj (Option.some.inj h.2)
  | done =>
    obtain ⟨Y, hY⟩ := h
    cases hY
  | wait1 => cases h
  | wait5 _ => cases h.2

/-- A flight 4 the sender sent is the honest one. -/
theorem InvS.f4 {ph : SPhase P} {out : Option (Flight P)} (h : InvS T Hb rc sc ph out)
    {x : P.Flight4} (hx : out = some (.f4 x)) :
    x = ((eagerC T Hb rc sc).L, (eagerC T Hb rc sc).tg) := by
  subst hx
  cases ph with
  | wait5 _ => exact Flight.f4.inj (Option.some.inj h.2)
  | done =>
    obtain ⟨Y, hY⟩ := h
    cases hY
  | wait1 => cases h
  | wait3 _ => cases h.2

/-- A flight 6 the sender sent carries its output salt. -/
theorem InvS.f6 {ph : SPhase P} {out : Option (Flight P)} (h : InvS T Hb rc sc ph out)
    {x : P.Flight6} (hx : out = some (.f6 x)) : x.1 = sc.ζ := by
  subst hx
  cases ph with
  | done =>
    obtain ⟨Y, hY⟩ := h
    cases hY
    rfl
  | wait1 => cases h
  | wait3 _ => cases h.2
  | wait5 _ => cases h.2

end Flights

/-- **Step 0b, classical activations**: from a state satisfying the invariant, `netC` from `ofW s`
is `w0pNetC` from `s`, with the final state mapped by `ofW`; the invariant is kept. Every port in
every phase: the releases, `deliver`s before a release or repeated, `read`, `inject`. -/
theorem netC_ofW (q : NetQ P) (s : W0PState P) (hs : InvW s) :
    netC q (ofW s) = pure ((w0pNetC q s).1, ofW (w0pNetC q s).2) ∧ InvW (w0pNetC q s).2 := by
  obtain ⟨⟨rc, σ, rph, rout⟩, ⟨sc, msgs, sph, sout⟩, T, Hb⟩ := s
  obtain ⟨hR, hS⟩ := hs
  dsimp only at hR hS
  rcases q with i | i | ⟨i, m⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · -- `deliver 0`: the sender processes the receiver's last flight
      cases rout with
      | none => exact ⟨rfl, hR, hS⟩
      | some m =>
        cases sph with
        | wait1 =>
          cases m with
          | f1 x =>
            obtain rfl := InvR.f1 hR rfl
            exact ⟨rfl, hR, rfl, rfl⟩
          | f2 _ | f3 _ | f4 _ | f5 _ | f6 _ => exact ⟨rfl, hR, hS⟩
        | wait3 L =>
          obtain ⟨rfl, rfl⟩ := hS
          cases m with
          | f3 x =>
            obtain rfl := InvR.f3 hR rfl
            exact ⟨rfl, hR, rfl, rfl⟩
          | f1 _ | f2 _ | f4 _ | f5 _ | f6 _ => exact ⟨rfl, hR, rfl, rfl⟩
        | wait5 st =>
          obtain ⟨rfl, rfl⟩ := hS
          cases m with
          | f5 x =>
            obtain ⟨ab', u⟩ := x
            obtain rfl : ab' = rc.ab := InvR.f5 hR rfl
            cases msgs with
            | none => exact ⟨rfl, hR, rfl, rfl⟩
            | some M => exact ⟨rfl, hR, _, rfl⟩
          | f1 _ | f2 _ | f3 _ | f4 _ | f6 _ => exact ⟨rfl, hR, rfl, rfl⟩
        | done => cases m <;> exact ⟨rfl, hR, hS⟩
    · -- `deliver 1`: the receiver starts, or processes the sender's last flight
      cases rph with
      | start =>
        subst hR
        exact ⟨rfl, rfl, hS⟩
      | wait2 =>
        cases sout with
        | none => exact ⟨rfl, hR, hS⟩
        | some m =>
          cases m with
          | f2 x =>
            obtain rfl := InvS.f2 hS rfl
            exact ⟨rfl, ⟨rfl, rfl⟩, hS⟩
          | f1 _ | f3 _ | f4 _ | f5 _ | f6 _ => exact ⟨rfl, hR, hS⟩
      | wait4 h =>
        obtain ⟨rfl, rfl⟩ := hR
        cases sout with
        | none => exact ⟨rfl, ⟨rfl, rfl⟩, hS⟩
        | some m =>
          cases m with
          | f4 x =>
            obtain rfl := InvS.f4 hS rfl
            cases σ with
            | none => exact ⟨rfl, ⟨rfl, rfl⟩, hS⟩
            | some σ =>
              cases hacc : Receiver.accepts T Hb rc
                  (Hb (Sender.packet T sc (Receiver.flight1 T rc)))
                (Sender.packet T sc (Receiver.flight1 T rc), Sender.tags T sc rc.ρ) with
              | false =>
                refine ⟨?_, ?_⟩
                · simp only [netC, recvStep, w0pNetC, W0PState.recv, receiverOn, Receiver.onFlight4,
                    ofW, eagerC, hacc, fin_one_eq_zero, ↓reduceIte, Bool.false_eq_true]
                  rfl
                · simp only [w0pNetC, W0PState.recv, receiverOn, Receiver.onFlight4, eagerC, hacc,
                    fin_one_eq_zero, ↓reduceIte, Bool.false_eq_true]
                  exact ⟨rfl, hS⟩
              | true =>
                refine ⟨?_, ?_⟩
                · simp only [netC, recvStep, w0pNetC, W0PState.recv, receiverOn, Receiver.onFlight4,
                    ofW, eagerC, hacc, fin_one_eq_zero, ↓reduceIte, Receiver.flight5,
                        Option.map_some]
                  rfl
                · simp only [w0pNetC, W0PState.recv, receiverOn, Receiver.onFlight4, eagerC, hacc,
                    fin_one_eq_zero, ↓reduceIte, Receiver.flight5, Option.map_some]
                  exact ⟨⟨rfl, _, rfl⟩, hS⟩
          | f1 _ | f2 _ | f3 _ | f5 _ | f6 _ => exact ⟨rfl, ⟨rfl, rfl⟩, hS⟩
      | wait6 lab =>
        obtain ⟨rfl, u, rfl⟩ := hR
        cases sout with
        | none => exact ⟨rfl, ⟨rfl, u, rfl⟩, hS⟩
        | some m =>
          cases m with
          | f6 x =>
            obtain ⟨ζ', Y⟩ := x
            obtain rfl : ζ' = sc.ζ := InvS.f6 hS rfl
            cases σ with
            | none => exact ⟨rfl, ⟨rfl, u, rfl⟩, hS⟩
            | some σ =>
              refine ⟨?_, ⟨u, rfl⟩, hS⟩
              simp only [netC, recvStep, w0pNetC, W0PState.recv, receiverOn, Receiver.output, ofW,
                eagerC, readPad, zmod2_add_add, fin_one_eq_zero, ↓reduceIte]
              rfl
          | f1 _ | f2 _ | f3 _ | f4 _ | f5 _ => exact ⟨rfl, ⟨rfl, u, rfl⟩, hS⟩
      | done o =>
        cases sout with
        | none => exact ⟨rfl, hR, hS⟩
        | some m => cases m <;> exact ⟨rfl, hR, hS⟩
      | aborted =>
        cases sout with
        | none => exact ⟨rfl, hR, hS⟩
        | some m => cases m <;> exact ⟨rfl, hR, hS⟩
  · exact ⟨rfl, hR, hS⟩
  · exact ⟨rfl, hR, hS⟩
  · exact ⟨rfl, hR, hS⟩

/-- **Step 0b, party inputs**: `inputP` from `ofW s` is `w0pInput` from `s`, with the final state
mapped by `ofW`; inputs keep the invariant. -/
theorem inputP_ofW (i : Fin 2) (x : BatchInput P) (s : W0PState P) :
    inputP i x (ofW s) = ((w0pInput i x s).1, ofW (w0pInput i x s).2) ∧
      (InvW s → InvW (w0pInput i x s).2) := by
  obtain ⟨⟨rc, σ, rph, rout⟩, ⟨sc, msgs, sph, sout⟩, T, Hb⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases x <;> cases msgs <;> exact ⟨rfl, id⟩
  · cases x with
    | choose σ' => cases σ <;> exact ⟨rfl, id⟩
    | query => cases rph <;> exact ⟨rfl, id⟩
    | send _ => exact ⟨rfl, id⟩

section Machines

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **Step 0b, every activation**: from a state `s` of `W₀P` satisfying the invariant, the
activation of `W₀P` is a program `p` mapped into states satisfying the invariant, and the activation
of `POuter … h0` from `ofW s` is the same program, mapped likewise and then by `ofW`. The party
port and the classical network calls are pure (`p = pure ()`); the two gates are the same query, on
the same table, since `(ofW s).e.T = s.T` and `(ofW s).e.Hb = s.Hb`. -/
theorem step0b_step (q : PIdx P) (s : W0PState P) (hs : InvW s) :
    ∃ (X : Type) (p : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P q)
      (fun _ : Empty => Empty) OracleSpec.empty) X) (g : X → RSpec P q × W0PState P),
      (∀ x, InvW (g x).2) ∧ ((W₀P P encS keyS).handle q).run s = g <$> p ∧
        ((POuter P encS keyS H (PCfg.h0 P)).handle q).run (ofW s) =
          (fun x => ((g x).1, ofW (g x).2)) <$> p := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · obtain ⟨h1, h2⟩ := inputP_ofW i x s
    refine ⟨Unit, pure (), fun _ => w0pInput i x s, fun _ => h2 hs, rfl, ?_⟩
    show pure (inputP i x (ofW s)) = _
    rw [h1]
    rfl
  · exact ⟨Unit, pure (), fun _ => (.inl none, s), fun _ => hs, rfl, rfl⟩
  · rcases q with i | i | ⟨i, m⟩ | cq
    · obtain ⟨h1, h2⟩ := netC_ofW (.deliver i) s hs
      refine ⟨Unit, pure (), fun _ => Prod.map .inr id (w0pNetC (.deliver i) s), fun _ => h2, rfl,
        ?_⟩
      show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.deliver i) (ofW s)) = _
      rw [h1]
      rfl
    · obtain ⟨h1, h2⟩ := netC_ofW (.read i) s hs
      refine ⟨Unit, pure (), fun _ => Prod.map .inr id (w0pNetC (.read i) s), fun _ => h2, rfl, ?_⟩
      show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.read i) (ofW s)) = _
      rw [h1]
      rfl
    · obtain ⟨h1, h2⟩ := netC_ofW (.inject i m) s hs
      refine ⟨Unit, pure (), fun _ => Prod.map .inr id (w0pNetC (.inject i m) s), fun _ => h2, rfl,
        ?_⟩
      show (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (netC (.inject i m) (ofW s)) = _
      rw [h1]
      rfl
    · cases cq with
      | mainQuery =>
        refine ⟨_, ProbOracleComp.query
          (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
            (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl (mainGateOp P s.T Function.Embedding.inr)), fun _ => (.inr none, s), fun _ => hs,
          ?_, ?_⟩
        · rw [map_eq_bind_pure_comp]
          rfl
        · rw [map_eq_bind_pure_comp]
          rfl
      | bindQuery =>
        refine ⟨_, ProbOracleComp.query
          (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
            (fun _ : Empty => Empty) OracleSpec.empty)
          (.inl (bindGateOp P s.Hb Function.Embedding.inr)), fun _ => (.inr none, s), fun _ => hs,
          ?_, ?_⟩
        · rw [map_eq_bind_pure_comp]
          rfl
        · rw [map_eq_bind_pure_comp]
          rfl

/-- The initial states of `W₀P` satisfy the invariant: both parties in their first phase, with no
flight sent. -/
theorem W₀P_init_inv : ∀ s ∈ (W₀P P encS keyS).init.eval.support, InvW s := by
  have hinit : (W₀P P encS keyS).init =
      (fun x : P.Table × P.BindTable × RecvCoins P × SendCoins P =>
        (⟨RState.init x.2.2.1, SState.init x.2.2.2, x.1, x.2.1⟩ : W0PState P)) <$> do
        let T ← ProbComp.uniform P.Table
        let Hb ← ProbComp.uniform P.BindTable
        let rc ← recvCoinsS P keyS
        let sc ← sendCoinsS P encS
        return (T, Hb, rc, sc) := by
    simp only [W₀P, map_bind, map_pure]
  intro s hs
  have h2 := (congrArg ProbComp.eval hinit).trans (ProbComp.eval_map _ _)
  rw [h2] at hs
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact ⟨rfl, rfl⟩

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 0b from its initial laws**: once the initial law of `POuter … h0` is that of `W₀P`
mapped by `ofW`, the two machines run every program alike. -/
theorem step0b_of_init
    (hinit : (POuter P encS keyS H (PCfg.h0 P)).init.eval = (W₀P P encS keyS).init.eval.map ofW)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h0 P)).run Y ρ = (W₀P P encS keyS).run Y ρ :=
  run_eq_of_map_on _ _ InvW ofW (step0b_step encS keyS H) hinit
    (W₀P_init_inv encS keyS) Y ρ

/-- **The real execution with no party corrupted is the adversary in front of `POuter … h0`**,
once the initial laws of step 0b agree (`exec_eq_W₀P` and `step0b_of_init`). -/
theorem exec_eq_POuter_h0_of_init (κ : ℕ)
    (hinit : (POuter P encS keyS H (PCfg.h0 P)).init.eval = (W₀P P encS keyS).init.eval.map ofW)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ ∅).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h0 P))).run Z ρ :=
  (exec_eq_W₀P P encS keyS κ A Z ρ).trans
    (QMachine.run_comp_congr _ (fun Y σ => (step0b_of_init encS keyS H hinit Y σ).symm) Z ρ)

end Machines


/-! ### (b) Step 1 through G4 -/

section Step1

variable {H : RowHiding P}

/-- **The decoding-failure event of step 1**: on the table of `h0` (and of `h1`), the receiver's
decryption of the honest packet is not the true labels `rᵢ + bᵢ Δ`. -/
def DecBad (H : RowHiding P) (d : Draws P H) : Prop :=
  Receiver.labels (d.table (PCfg.h0 P)) d.rc d.ρ
      (Sender.packet (d.table (PCfg.h0 P)) d.sc (firstFlight d.n)) ≠
    trueLabels d.sc d.b (Sender.delta (d.table (PCfg.h0 P)) d.sc d.ρ)

/-- With the true labels, the receiver accepts the honest flight 4: the digest is the packet's,
honest ciphertexts pass the format check (`HonestFormat`), and the honest tags pass the checks
(`honest_check`, as `π Δ = 1`). -/
theorem accepts_of_labels (hfmt : HonestFormat P) (T : P.Table) (Hb : P.BindTable)
    (rc : RecvCoins P) (sc : SendCoins P) (f1 : P.Flight1)
    (hlab : Receiver.labels T rc rc.ρ (Sender.packet T sc f1) =
      trueLabels sc rc.b (Sender.delta T sc rc.ρ)) :
    Receiver.accepts T Hb rc (Hb (Sender.packet T sc f1))
      (Sender.packet T sc f1, Sender.tags T sc rc.ρ) = true := by
  have hΔ := pi_delta T sc rc.ρ
  unfold Receiver.accepts
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨trivial, fun i => hfmt _ _ _ _ _ _⟩, ?_⟩
  unfold Receiver.checksPass
  refine decide_eq_true fun j => ?_
  show Sender.tags T sc rc.ρ j (P.π (mix (T.columns rc.ρ j)
      (Receiver.labels T rc rc.ρ (Sender.packet T sc f1)))) =
    T.bit sc.η rc.ρ j (P.π (mix (T.columns rc.ρ j)
      (Receiver.labels T rc rc.ρ (Sender.packet T sc f1))))
      (mix (T.columns rc.ρ j) (Receiver.labels T rc rc.ρ (Sender.packet T sc f1)))
  rw [hlab]
  exact congrArg (T.bit sc.η rc.ρ j _) (honest_check P.π hΔ (T.columns rc.ρ j) sc.r rc.b
    (x := mix (T.columns rc.ρ j) (trueLabels sc rc.b (Sender.delta T sc rc.ρ))) rfl)

/-- **Off the decoding-failure event, `h0` and `h1` are the same state.** They differ only in
`dec`: the receiver's labels (decrypted, or true) and its decision after flight 4 (the checks, or
accept). -/
theorem eagerOf_h0_h1 (hfmt : HonestFormat P) (d : Draws P H) (hd : ¬ DecBad H d) :
    eagerOf H (PCfg.h0 P) d = eagerOf H (PCfg.h1 P) d := by
  have hlab := not_not.mp hd
  have hacc : Receiver.accepts (d.table (PCfg.h0 P)) d.Hb d.rc
      (d.Hb (Sender.packet (d.table (PCfg.h0 P)) d.sc (firstFlight d.n)))
      (Sender.packet (d.table (PCfg.h0 P)) d.sc (firstFlight d.n),
        Sender.tags (d.table (PCfg.h0 P)) d.sc d.ρ) = true :=
    accepts_of_labels hfmt (d.table (PCfg.h0 P)) d.Hb d.rc d.sc (firstFlight d.n) hlab
  have hL : tailPacket H ∅ (d.table (PCfg.h0 P)) d.sc (firstFlight d.n) (honestLabels d.sc) d.tl =
      Sender.packet (d.table (PCfg.h0 P)) d.sc (firstFlight d.n) :=
    tailPacket_empty H _ d.sc _ d.tl
  have h0 : PCfg.h0 P = ⟨true, .sel, .real, ∅, false, .labels, false, .table, false, false⟩ := rfl
  have h1 : PCfg.h1 P = ⟨true, .sel, .truth, ∅, false, .labels, false, .table, false, false⟩ := rfl
  have ht : d.table (PCfg.h1 P) = d.table (PCfg.h0 P) := rfl
  simp only [eagerOf, ht]
  rw [h1]
  rw [h0] at hlab hacc hL ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, hL, hlab, hacc]

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (H) in
/-- **Step 1 (G4)**: the hybrids `h0` and `h1` put probabilities within the probability of the
decoding-failure event on every event. -/
theorem step1_le (hfmt : HonestFormat P) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((POuter P encS keyS H (PCfg.h0 P)).run Y ρ).toOuterMeasure S).toReal -
        (((POuter P encS keyS H (PCfg.h1 P)).run Y ρ).toOuterMeasure S).toReal| ≤
      ((drawAll P encS keyS H).eval.toOuterMeasure {d | DecBad H d}).toReal := by
  have hc := Cslib.Probability.CloseTo.map_of_bad (drawAll P encS keyS H).eval
    {d | DecBad H d} (eagerOf H (PCfg.h0 P)) (eagerOf H (PCfg.h1 P))
    (fun d _ hd => eagerOf_h0_h1 hfmt d hd)
  rw [← init₀_eval encS keyS H _, ← init₀_eval encS keyS H _] at hc
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  refine Cslib.Probability.CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg ?_ S
  rw [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact hc.bind_left _

variable (H) in
/-- **Step 1 with its bound**: given `Pr[DecBad] ≤ ε` (P1: `ε = S.decFail`, from
`Params.Sound.dec_correct`), the hybrids `h0` and `h1`
are within `ε`. -/
theorem step1_le_of (hfmt : HonestFormat P) {ε : ℝ}
    (hε : ((drawAll P encS keyS H).eval.toOuterMeasure {d | DecBad H d}).toReal ≤ ε)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((POuter P encS keyS H (PCfg.h0 P)).run Y ρ).toOuterMeasure S).toReal -
        (((POuter P encS keyS H (PCfg.h1 P)).run Y ρ).toOuterMeasure S).toReal| ≤ ε :=
  (step1_le H encS keyS hfmt Y ρ S).trans hε

end Step1

/-! ### (c) The shape of step 5 -/

section Step5

/-- The state `s` with the main table `T`. -/
def setT (T : P.Table) (s : PSt P) : PSt P := { s with e := { s.e with T := T } }

/-- A party input does not read the main table. -/
theorem inputP_setT (i : Fin 2) (x : BatchInput P) (T : P.Table) (s : PSt P) :
    inputP i x (setT T s) = ((inputP i x s).1, setT T (inputP i x s).2) := by
  obtain ⟨e, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases σ <;> cases msgs <;> rfl

/-- **The classical activations do not read the main table**: `netC` from `setT T s` is `netC`
from `s`, with `setT T` on the final state. -/
theorem netC_setT (q : NetQ P) (T : P.Table) (s : PSt P) :
    netC q (setT T s) = (fun r => (r.1, setT T r.2)) <$> netC q s := by
  obtain ⟨e, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  rcases q with i | i | ⟨i, m⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · cases rout with
      | none => rfl
      | some m =>
        cases sph <;> cases m <;> try rfl
        cases msgs with
        | none => rfl
        | some M =>
          simp only [netC, sendStep, setT, ↓reduceIte, map_bind, map_pure]
    · cases rph with
      | start => rfl
      | wait4 =>
        cases sout with
        | none => rfl
        | some m =>
          cases m <;> try rfl
          cases σ with
          | none => rfl
          | some σ =>
            cases hacc : e.acc with
            | false => simp only [netC, recvStep, setT, fin_one_eq_zero, ↓reduceIte, hacc, map_pure]
            | true =>
              simp only [netC, recvStep, setT, fin_one_eq_zero, ↓reduceIte, hacc, map_bind,
                map_pure]
      | wait6 =>
        cases sout with
        | none => rfl
        | some m =>
          cases m <;> try rfl
          cases σ with
          | none => rfl
          | some σ =>
            cases hr : e.rPad with
            | some r => simp only [netC, recvStep, setT, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
            | none =>
              cases msgs <;>
                simp only [netC, recvStep, setT, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
      | wait2 | done _ | aborted =>
        cases sout with
        | none => rfl
        | some m => cases m <;> rfl
  · rfl
  · rfl
  · rfl

/-- **The relation of step 5**, at cover bound `κ`: one state `s` on side B (`emb = false`, table
`T₁ = s.e.T`), and at the nonce `n` the same state with the table `G n` on side A (`emb = true`),
which agrees with `T₁` off the cells `D n`, where every address lies in at most `κ` of the sets
`D n`. The cells `D n` depend on the common draws (`T₁`, `η`, `ρ`, `ζ`, `ab`), so they are part of
the relation, as `QMachine.abs_sub_run_withInit_le` takes one relation for every common draw. The
classical activations keep the relation (`netC_setT`, `inputP_setT`: they never read or change
`e`). -/
def EmbRel (κ : ℕ) (a b : Oracle.Nonce P → PSt P) : Prop :=
  ∃ (s : PSt P) (G : Oracle.Nonce P → P.Table) (D : Oracle.Nonce P → Finset P.Addr),
    (∀ x, (Finset.univ.filter fun n => x ∈ D n).card ≤ κ) ∧
    (∀ n x, x ∉ D n → G n x = s.e.T x) ∧
    a = (fun n => setT (G n) s) ∧ b = fun _ => s

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The coupling of step 5** (stated; P1 proves it): every activation of `POuter₀` from
`EmbRel κ`-related families is coupled with cost `mainCost P` (one per coherent main-table query)
and energy constant `2 √κ`. P1 instantiates `D n = hiddenCells P (T₁.checkExp ρ) (T₁.gamma ρ) η ρ ζ
ab n`, `G n = Oracle.embT η ρ ζ ab n W U T₁` and `κ = |Row → L|` (`HiddenCover`). The proof is a
shorter copy of `Sender.Prog.progCoupled`: the party port and the adversary's party inputs are
`.ret`; `deliver`, `read`, `inject` are the same private samples on both sides (`netC_setT`), then
`.ret`; the packet-hash gate is `.same`; the main-table gate is the one `.query`, with
`mainEnergy_cover`. There is no trigger: the relation is static. -/
def Step5Coupled (κ : ℕ) : Prop :=
  (POuter₀ P encS keyS H).HandlerCoupled (N := Oracle.Nonce P) (2 * √(κ : ℝ)) (EmbRel κ)
    (mainCost P)

end Step5

end QromOT.BatchOTq.Passive
