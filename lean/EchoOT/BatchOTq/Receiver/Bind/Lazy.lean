module

public import EchoOT.BatchOTq.Receiver.Bind.Family
public import EchoOT.BatchOTq.Receiver.Bind.Uniform

/-!
# Step 2a: the shadow world is side A of the opening step (exact)

`Wsh` (shadow) and `WopA` (side A of the opening step) give every program the same law
(`step2a`). Writing `η` for the salt and `S` for its slice:

* in `Wsh`, the gate before flight 4 is `S.piecewise V Hb`, the digest is `Hb L`, and from flight 4
  on the gate is `Hb`;
* in `WopA`, the gate before flight 4 is `S.piecewise U K`, the digest is a uniform coin `h`, and
  from flight 4 on the gate is `update K L h`.

Identifying the two resamples `Hb L` at the packet `L`, which is adaptive: it depends on flight 1,
which depends on the adversary's queries to the gate. This is exact only through a **lazy world**
(S1): no gate touches the slice `S` of the packet hash before flight 4, since the gate before
flight 4 uses `V` (respectively `U`) there. So the lazy world `Lz2a` leaves it unsampled: it draws
the digest at flight 1 and the packet hash on `S` at flight 4 (`lzSend2a`), and both worlds are
`Lz2a` by `run_eq_of_kernel` (`Wsh_eq_Lz2a`, `WopA_eq_Lz2a`).

**Invariant** (`Inv2a`): before flight 4 the gate is a shadow (`pre = some G`), so it does not read
the packet hash at all, and the digest coin is unset before flight 1 and set after it.

**Kernels.** `fillSh` and `fillOp` fill the unsampled slice in:

* `fillSh`, before flight 1: `Hb := S.piecewise F Hb`; after flight 1 (with the lazy digest `h`):
  `Hb := update (S.piecewise F Hb) L h`, and the digest coin is forgotten;
* `fillOp`, before flight 1: `Hb := S.piecewise F Hb` and the digest coin `h`; after flight 1:
  `Hb := S.piecewise F Hb`;
* after flight 4 both are the identity.

The step at flight 1 is `unif_point_resample` (a uniform table and its value at `L` have the law
of the table updated at `L` to an independent uniform value), with `S.piecewise (update F L h) Hb =
update (S.piecewise F Hb) L h` for `L ∈ S`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Bind

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### The lazy world -/

/-- The slice of the sender's salt. -/
abbrev BState.slice (s : BState P) : Finset P.Packet := saltSlice P s.snd.coins.η

/-- The sender's packet, from flight 1. -/
abbrev BState.packet (s : BState P) (f1 : P.Flight1) : P.Packet :=
  Sender.packet s.T s.snd.coins f1

/-- **The lazy sender of step 2a**: it draws the digest at flight 1, and the packet hash on the
slice of the salt at flight 4; otherwise it is `bSendOn false`. -/
noncomputable def lzSend2a (s : BState P) (m : Flight P) : ProbComp (NetR P × BState P) :=
  match s.snd.phase, m with
  | .wait1, .f1 _ => do
    let h ← ProbComp.uniform (BitVec P.wb)
    return bSendOn false { s with dig := some h } m
  | .wait3 _, .f3 _ => do
    let F ← ProbComp.uniform P.BindTable
    return bSendOn false { s with Hb := s.slice.piecewise F s.Hb } m
  | _, _ => pure (bSendOn false s m)

variable (P) in
/-- **The lazy world of step 2a**, with the shadow world's initial law. -/
noncomputable def Lz2a [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
    [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  flatWorld P (initSh P encS) lzSend2a

/-- The invariant of the lazy world: before flight 4 the gate is a shadow; the digest coin is unset
before flight 1 and set after it. -/
def Inv2a (s : BState P) : Prop :=
  match s.snd.phase with
  | .wait1 => s.dig = none ∧ ∃ G, s.pre = some G
  | .wait3 _ => (∃ h, s.dig = some h) ∧ ∃ G, s.pre = some G
  | _ => True

/-- The kernel to the shadow world. -/
def fillSh (s : BState P) (F : P.BindTable) : BState P :=
  match s.snd.phase with
  | .wait1 => { s with Hb := s.slice.piecewise F s.Hb }
  | .wait3 f1 =>
    { s with Hb := { s with Hb := s.slice.piecewise F s.Hb }.prog (s.packet f1), dig := none }
  | _ => s

/-- The kernel to side A of the opening step. -/
def fillOp (s : BState P) (z : P.BindTable × BitVec P.wb) : BState P :=
  match s.snd.phase with
  | .wait1 => { s with Hb := s.slice.piecewise z.1 s.Hb, dig := some z.2 }
  | .wait3 _ => { s with Hb := s.slice.piecewise z.1 s.Hb }
  | _ => s

/-! ### Facts about the slice -/

theorem packet_mem_slice (s : BState P) (f1 : P.Flight1) : s.packet f1 ∈ s.slice :=
  mem_saltSlice.mpr rfl

theorem piecewise_update {S : Finset P.Packet} {L : P.Packet} (hL : L ∈ S) (F Hb : P.BindTable)
    (h : BitVec P.wb) :
    S.piecewise (Function.update F L h) Hb = Function.update (S.piecewise F Hb) L h := by
  funext x
  by_cases hx : x = L
  · subst hx
    simp [Finset.piecewise_eq_of_mem _ _ _ hL]
  · by_cases hs : x ∈ S <;> simp [hs, Function.update_of_ne hx]

theorem piecewise_piecewise_right (S : Finset P.Packet) (V F Hb : P.BindTable) :
    S.piecewise V (S.piecewise F Hb) = S.piecewise V Hb := by
  funext x
  by_cases hs : x ∈ S <;> simp [hs]

/-! ### The frame of the kernels -/

/-- The phases after flight 4. -/
def BPhase.late : BPhase P → Prop
  | .wait5 _ => True
  | .done => True
  | _ => False

theorem bSendOn_late (tw : Bool) (s : BState P) (m : Flight P) (h : s.snd.phase.late) :
    (bSendOn tw s m).2.snd.phase.late := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 => exact h.elim
  | wait3 _ => exact h.elim
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => trivial
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some st) (some f5) with _ | f6
        · simp only [bSendOn, h6]; trivial
        · simp only [bSendOn, h6]; trivial
    | _ => trivial
  | done => cases m <;> trivial


theorem Inv2a_of_late (s : BState P) (h : s.snd.phase.late) : Inv2a s := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph <;> first | exact h.elim | trivial

/-- A late sender step on both sides, with kernels that are the identity on late states. -/
theorem hsend_late {Z : Type} (ν : PMF Z) (fill : BState P → Z → BState P)
    (hfill : ∀ s z, s.snd.phase.late → fill s z = s) (s : BState P) (m : Flight P)
    (hs : s.snd.phase.late) :
    (ν.bind fun z => (pure (bSendOn false (fill s z) m) : ProbComp _).eval) =
      (pure (bSendOn false s m) : ProbComp (NetR P × BState P)).eval.bind
        fun x => ν.map fun z => (x.1, fill x.2 z) := by
  have h₁ : ∀ z, fill s z = s := fun z => hfill s z hs
  have h₂ : ∀ z, fill (bSendOn false s m).2 z = (bSendOn false s m).2 :=
    fun z => hfill _ z (bSendOn_late false s m hs)
  simp only [h₁, h₂, ProbComp.eval_pure, PMF.bind_const, PMF.pure_bind, map_fun_const,
    Prod.mk.eta]

/-- A sender step that ignores the flight on both sides. -/
theorem hsend_noop {Z : Type} (ν : PMF Z) (fill : BState P → Z → BState P) (s : BState P)
    (m : Flight P) (h₁ : ∀ z, bSendOn false (fill s z) m = (none, fill s z))
    (h₂ : bSendOn false s m = (none, s)) :
    (ν.bind fun z => (pure (bSendOn false (fill s z) m) : ProbComp _).eval) =
      (pure (bSendOn false s m) : ProbComp (NetR P × BState P)).eval.bind
        fun x => ν.map fun z => (x.1, fill x.2 z) := by
  simp only [h₁, h₂]
  exact noop_fill ν fill s none

theorem fillSh_late (s : BState P) (F : P.BindTable) (h : s.snd.phase.late) : fillSh s F = s := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph <;> first | exact h.elim | rfl

theorem fillOp_late (s : BState P) (z : P.BindTable × BitVec P.wb) (h : s.snd.phase.late) :
    fillOp s z = s := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph <;> first | exact h.elim | rfl

section Frame

variable (s : BState P)

theorem fillSh_rOut (F : P.BindTable) : (fillSh s F).rOut = s.rOut := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillSh_out (F : P.BindTable) : (fillSh s F).snd.out = s.snd.out := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillSh_T (F : P.BindTable) : (fillSh s F).T = s.T := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillSh_set (F : P.BindTable) (r : Option (Flight P)) :
    fillSh { s with rOut := r } F = { fillSh s F with rOut := r } := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillOp_rOut (z : P.BindTable × BitVec P.wb) : (fillOp s z).rOut = s.rOut := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillOp_out (z : P.BindTable × BitVec P.wb) : (fillOp s z).snd.out = s.snd.out := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillOp_T (z : P.BindTable × BitVec P.wb) : (fillOp s z).T = s.T := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillOp_set (z : P.BindTable × BitVec P.wb) (r : Option (Flight P)) :
    fillOp { s with rOut := r } z = { fillOp s z with rOut := r } := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl

theorem fillSh_gate (F : P.BindTable) (hs : Inv2a s) : (fillSh s F).gate = s.gate := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 => obtain ⟨-, G, rfl⟩ := hs; rfl
  | wait3 _ => obtain ⟨-, G, rfl⟩ := hs; rfl
  | wait5 _ => rfl
  | done => rfl

theorem fillOp_gate (z : P.BindTable × BitVec P.wb) (hs : Inv2a s) :
    (fillOp s z).gate = s.gate := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 => obtain ⟨-, G, rfl⟩ := hs; rfl
  | wait3 _ => obtain ⟨-, G, rfl⟩ := hs; rfl
  | wait5 _ => rfl
  | done => rfl

/-- A party input changes only the sender's input, which no kernel reads. -/
theorem bInput_eq (i : Fin 2) (x : BatchInput P) :
    ∃ msgs, (bInput i x s).2 = { s with snd := { s.snd with msgs := msgs } } ∧
      (bInput i x s).1 = none := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨msgs, by simp [bInput, hi], by simp [bInput, hi]⟩

theorem fillSh_input (i : Fin 2) (x : BatchInput P) (F : P.BindTable) :
    bInput i x (fillSh s F) = ((bInput i x s).1, fillSh (bInput i x s).2 F) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [bInput, hi]

theorem fillOp_input (i : Fin 2) (x : BatchInput P) (z : P.BindTable × BitVec P.wb) :
    bInput i x (fillOp s z) = ((bInput i x s).1, fillOp (bInput i x s).2 z) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [bInput, hi]

theorem Inv2a_input (i : Fin 2) (x : BatchInput P) (hs : Inv2a s) : Inv2a (bInput i x s).2 := by
  obtain ⟨msgs, h, -⟩ := bInput_eq s i x
  rw [h]
  exact hs

theorem Inv2a_set (r : Option (Flight P)) (hs : Inv2a s) : Inv2a { s with rOut := r } := hs

end Frame

/-! ### The sender steps -/

/-- The lazy world keeps the invariant. -/
theorem Inv2a_keep (s : BState P) (m : Flight P) (hs : Inv2a s) :
    ∀ x ∈ (lzSend2a s m).eval.support, Inv2a x.2 := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 =>
    obtain ⟨hd, G, rfl⟩ := hs
    cases m with
    | f1 f1 =>
      intro x hx
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      obtain ⟨h, -, rfl⟩ := hx
      exact ⟨⟨h, rfl⟩, G, rfl⟩
    | _ =>
      intro x hx
      simp only [lzSend2a, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact ⟨hd, G, rfl⟩
  | wait3 f1 =>
    cases m with
    | f3 ρ =>
      intro x hx
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      obtain ⟨F, -, rfl⟩ := hx
      trivial
    | _ =>
      intro x hx
      simp only [lzSend2a, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact hs
  | wait5 st =>
    intro x hx
    cases m <;>
    · simp only [lzSend2a, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact Inv2a_of_late _ (bSendOn_late false _ _ trivial)
  | done =>
    intro x hx
    cases m <;>
    · simp only [lzSend2a, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact Inv2a_of_late _ (bSendOn_late false _ _ trivial)

/-- **The sender step, shadow world against the lazy world.** -/
theorem hsend_sh (s : BState P) (m : Flight P) (hs : Inv2a s) :
    ((𝒰 P.BindTable).bind fun F =>
      (pure (bSendOn false (fillSh s F) m) : ProbComp (NetR P × BState P)).eval) =
      (lzSend2a s m).eval.bind fun x => (𝒰 P.BindTable).map fun F => (x.1, fillSh x.2 F) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 =>
    obtain ⟨rfl, G, rfl⟩ := hs
    cases m with
    | f1 f1 =>
      have hL : Sender.packet T c f1 ∈ saltSlice P c.η := mem_saltSlice.mpr rfl
      have hl : ∀ F : P.BindTable,
          (saltSlice P c.η).piecewise F Hb (Sender.packet T c f1) = F (Sender.packet T c f1) :=
        fun F => Finset.piecewise_eq_of_mem _ _ _ hL
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def, bSendOn, fillSh,
        BState.digest, BState.prog, BState.slice, BState.packet, Option.getD_none,
        Option.getD_some, hl]
      refine (unif_point_resample (Sender.packet T c f1) (fun F h => PMF.pure (some (Flight.f2 h),
        (⟨⟨c, msgs, .wait3 f1, some (.f2 h)⟩, T, (saltSlice P c.η).piecewise F Hb, some G, none,
          rOut⟩ : BState P)))).trans ?_
      simp only [piecewise_update hL]
      exact PMF.bind_comm _ _ _
    | f2 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f3 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f4 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f5 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f6 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
  | wait3 f1 =>
    obtain ⟨⟨h, rfl⟩, G, rfl⟩ := hs
    cases m with
    | f3 ρ =>
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def, bSendOn, fillSh, coinsAt3,
        BState.prog, BState.slice, BState.packet, Bool.false_eq_true, ite_false,
        PMF.bind_const]
    | f1 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f2 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f4 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f5 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f6 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
  | wait5 st =>
    cases m <;> exact hsend_late _ _ fillSh_late _ _ trivial
  | done =>
    cases m <;> exact hsend_late _ _ fillSh_late _ _ trivial

/-- **The sender step, side A of the opening step against the lazy world.** -/
theorem hsend_op (s : BState P) (m : Flight P) (hs : Inv2a s) :
    ((𝒰 (P.BindTable × BitVec P.wb)).bind fun z =>
      (pure (bSendOn false (fillOp s z) m) : ProbComp (NetR P × BState P)).eval) =
      (lzSend2a s m).eval.bind fun x =>
        (𝒰 (P.BindTable × BitVec P.wb)).map fun z => (x.1, fillOp x.2 z) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 =>
    obtain ⟨rfl, G, rfl⟩ := hs
    cases m with
    | f1 f1 =>
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def, uniform_prod_bind, bSendOn,
        fillOp, BState.digest, BState.slice, Option.getD_some, PMF.bind_const]
      exact PMF.bind_comm _ _ _
    | f2 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f3 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f4 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f5 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f6 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
  | wait3 f1 =>
    obtain ⟨⟨h, rfl⟩, G, rfl⟩ := hs
    cases m with
    | f3 ρ =>
      simp only [lzSend2a, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def, uniform_prod_bind, bSendOn,
        fillOp, BState.slice, PMF.bind_const]
    | f1 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f2 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f4 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f5 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
    | f6 _ => exact hsend_noop _ _ _ _ (fun _ => rfl) rfl
  | wait5 st =>
    cases m <;> exact hsend_late _ _ fillOp_late _ _ trivial
  | done =>
    cases m <;> exact hsend_late _ _ fillOp_late _ _ trivial

/-! ### The initial laws -/

section Init

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

/-- A draw moved past three others. -/
theorem bind_comm_three {α β δ ε γ : Type} (p : PMF α) (q : PMF β) (r : PMF δ) (t : PMF ε)
    (f : α → β → δ → ε → PMF γ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => t.bind fun d => f a b c d) =
      q.bind fun b => r.bind fun c => t.bind fun d => p.bind fun a => f a b c d := by
  rw [PMF.bind_comm p q]
  exact congrArg _ (funext fun b => bind_comm_two _ _ _ _)

/-- The lazy world's initial law, with the kernel to the shadow world, is the shadow world's. -/
theorem initSh_fillSh :
    (initSh P encS).eval =
      (initSh P encS).eval.bind fun s => (𝒰 P.BindTable).map (fillSh s) := by
  simp only [initSh, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def, fillSh, BSnd.init, BState.slice]
  refine congrArg _ (funext fun T => ?_)
  rw [bind_comm_two (𝒰 P.BindTable) (𝒰 P.BindTable) (sendCoinsS P encS).eval,
    bind_comm_two (𝒰 P.BindTable) (𝒰 P.BindTable) (sendCoinsS P encS).eval]
  refine congrArg _ (funext fun V => congrArg _ (funext fun c => ?_))
  refine (unif_slice_resample (saltSlice P c.η) fun X =>
    PMF.pure (⟨⟨c, none, .wait1, none⟩, T, X, some ((saltSlice P c.η).piecewise V X), none,
      none⟩ : BState P)).symm.trans ?_
  refine congrArg _ (funext fun Hb => congrArg _ (funext fun F => ?_))
  simp only [piecewise_piecewise_right]

/-- The lazy world's initial law, with the kernel to side A of the opening step, is side A's. -/
theorem initOpA_fillOp :
    (initOpA P encS).eval =
      (initSh P encS).eval.bind fun s => (𝒰 (P.BindTable × BitVec P.wb)).map (fillOp s) := by
  simp only [initOpA, initSh, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def, uniform_prod_bind, fillOp, BSnd.init,
    BState.slice]
  refine congrArg _ (funext fun T => ?_)
  rw [bind_comm_three (𝒰 P.BindTable) (𝒰 P.BindTable) (𝒰 (BitVec P.wb)) (sendCoinsS P encS).eval,
    bind_comm_two (𝒰 P.BindTable) (𝒰 P.BindTable) (sendCoinsS P encS).eval]
  refine congrArg _ (funext fun V => ?_)
  rw [PMF.bind_comm (𝒰 (BitVec P.wb)) (sendCoinsS P encS).eval]
  refine congrArg _ (funext fun c => ?_)
  rw [PMF.bind_comm (𝒰 (BitVec P.wb)) (𝒰 P.BindTable)]
  refine (unif_slice_resample (saltSlice P c.η) fun X => (𝒰 (BitVec P.wb)).bind fun h =>
    PMF.pure (⟨⟨c, none, .wait1, none⟩, T, X, some ((saltSlice P c.η).piecewise V X), some h,
      none⟩ : BState P)).symm.trans ?_
  refine congrArg _ (funext fun Hb => congrArg _ (funext fun F => ?_))
  simp only [piecewise_piecewise_right]

theorem initSh_Inv : ∀ s ∈ (initSh P encS).eval.support, Inv2a s := by
  intro s hs
  simp only [initSh, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hs
  simp [Inv2a, BSnd.init]

end Init

/-! ### Step 2a -/

section Step2a

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- **The shadow world is the lazy world.** -/
theorem Wsh_eq_Lz2a (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wsh P encS).run Y ρ = (Lz2a P encS).run Y ρ :=
  flat_run_eq (fun s m => pure (bSendOn false s m)) lzSend2a Inv2a (𝒰 P.BindTable) fillSh
    (initSh P encS) (initSh P encS) fillSh_rOut fillSh_out fillSh_set fillSh_T
    (fun s z hs => fillSh_gate s z hs) (fun i x s z _ => fillSh_input s i x z)
    (fun i x s hs => Inv2a_input s i x hs) (fun s r hs => Inv2a_set s r hs) hsend_sh Inv2a_keep
    (initSh_fillSh encS) (initSh_Inv encS) Y ρ

variable (P) in
/-- **Side A of the opening step is the lazy world.** -/
theorem WopA_eq_Lz2a (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (WopA P encS).run Y ρ = (Lz2a P encS).run Y ρ :=
  flat_run_eq (fun s m => pure (bSendOn false s m)) lzSend2a Inv2a
    (𝒰 (P.BindTable × BitVec P.wb)) fillOp (initOpA P encS) (initSh P encS) fillOp_rOut
    fillOp_out fillOp_set fillOp_T (fun s z hs => fillOp_gate s z hs)
    (fun i x s z _ => fillOp_input s i x z) (fun i x s hs => Inv2a_input s i x hs)
    (fun s r hs => Inv2a_set s r hs) hsend_op Inv2a_keep (initOpA_fillOp encS) (initSh_Inv encS)
    Y ρ

variable (P) in
/-- **Step 2a** (exact): the shadow world and side A of the opening step give every program on the
routed interface, from every state of its wires, the same law. Both are the lazy world `Lz2a`. -/
theorem step2a (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wsh P encS).run Y ρ = (WopA P encS).run Y ρ :=
  (Wsh_eq_Lz2a P encS Y ρ).trans (WopA_eq_Lz2a P encS Y ρ).symm

end Step2a

end EchoOT.BatchOTq.Receiver.Bind
