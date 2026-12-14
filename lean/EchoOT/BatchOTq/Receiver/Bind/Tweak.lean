module

public import EchoOT.BatchOTq.Receiver.Bind.Lazy

/-!
# Step 3, Tweak: the opening world is the tweak world (exact)

In the opening world `Wop` the sender's coin `Δ₀` is first used at flight 4: before it the digest
is the coin `h`, so the packet is not formed. At flight 4 the packet encrypts `rᵢ + a Δ₀`, and the
tags and flight 6 use `Δ = Δ₀ + Γ(T, ρ)`. In the tweak world `Wtw` the coin holds `Δ` instead, and
flight 4 uses `Δ₀ := Δ + Γ` (`coinsAt3`): the packet encrypts `rᵢ + a (Δ + Γ)` and the tags and
flight 6 use `Δ` (the label space has characteristic 2). Both give every program the same law
(`step3`).

## Proof

Through a **lazy world** `Lz3`, whose sender draws `Δ₀` at flight 4 (`lzSend3`), by
`run_eq_of_kernel` twice (`Wop_eq_Lz3`, `Wtw_eq_Lz3`). The kernel `fillΔ` fills a fresh `Δ₀` in
before flight 4 and is the identity afterwards.

* **Invariant** (`Inv3`): before flight 4 the digest is a coin (`dig = some h`), so the reply to
  flight 1 does not read `Δ₀`.
* **At flight 4**, on the opening side the eager draw is the lazy draw. On the tweak side the
  eager sender uses `Δ₀ := D + Γ` for the drawn `D`: translation by `Γ`, which is even
  (`Params.tweak_even`), is a bijection of the odd labels (`addΓ`), so the law is the lazy one.
* **Initially**, `Δ₀` is uniform and independent of the other coins (`sendCoinsS_redelta`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Bind

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### The translation by the tweak -/

/-- The tweak is even. -/
theorem gamma_even (T : P.Table) (ρ : P.Seed) : P.π (T.gamma ρ) = 0 := by
  rw [Params.Table.gamma, P.tweak_even]

/-- **Translation by an even `Γ`** is a bijection of the odd labels. -/
def addΓ (Γ : P.L) (hΓ : P.π Γ = 0) : {Δ : P.L // P.π Δ = 1} ≃ {Δ : P.L // P.π Δ = 1} :=
  (Equiv.addRight Γ).subtypeEquiv fun D => by simp [map_add, hΓ]

theorem addΓ_apply (Γ : P.L) (hΓ : P.π Γ = 0) (D : {Δ : P.L // P.π Δ = 1}) :
    (addΓ Γ hΓ D).1 = D.1 + Γ := rfl

/-! ### The lazy world -/

/-- The state `s` with the sender's coin `Δ₀` set to `D`. -/
def BState.setΔ (s : BState P) (D : {Δ : P.L // P.π Δ = 1}) : BState P :=
  { s with snd := { s.snd with coins := { s.snd.coins with Δ₀ := D } } }

/-- **The lazy sender of step 3**: it draws `Δ₀` at flight 4; otherwise it is `bSendOn false`. -/
noncomputable def lzSend3 [Nonempty {Δ : P.L // P.π Δ = 1}] (s : BState P) (m : Flight P) :
    ProbComp (NetR P × BState P) :=
  match s.snd.phase, m with
  | .wait3 _, .f3 _ => do
    let D ← ProbComp.uniform {Δ : P.L // P.π Δ = 1}
    return bSendOn false (s.setΔ D) m
  | _, _ => pure (bSendOn false s m)

variable (P) in
/-- **The lazy world of step 3**, with the opening world's initial law. -/
noncomputable def Lz3 [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
    [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  flatWorld P (initOp P encS) lzSend3

/-- The invariant of the lazy world: before flight 4 the digest is a coin. -/
def Inv3 (s : BState P) : Prop :=
  match s.snd.phase with
  | .wait1 => ∃ h, s.dig = some h
  | .wait3 _ => ∃ h, s.dig = some h
  | _ => True

/-- The kernel: a fresh `Δ₀` before flight 4, nothing afterwards. -/
def fillΔ (s : BState P) (D : {Δ : P.L // P.π Δ = 1}) : BState P :=
  match s.snd.phase with
  | .wait1 => s.setΔ D
  | .wait3 _ => s.setΔ D
  | _ => s

/-! ### The frame of the kernel -/

section Frame

variable (s : BState P) (D : {Δ : P.L // P.π Δ = 1})

theorem fillΔ_rOut : (fillΔ s D).rOut = s.rOut := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillΔ_out : (fillΔ s D).snd.out = s.snd.out := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillΔ_T : (fillΔ s D).T = s.T := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillΔ_gate : (fillΔ s D).gate = s.gate := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl
theorem fillΔ_set (r : Option (Flight P)) :
    fillΔ { s with rOut := r } D = { fillΔ s D with rOut := r } := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s; cases ph <;> rfl

theorem fillΔ_late (h : s.snd.phase.late) : fillΔ s D = s := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph <;> first | exact h.elim | rfl

theorem fillΔ_input (i : Fin 2) (x : BatchInput P) :
    bInput i x (fillΔ s D) = ((bInput i x s).1, fillΔ (bInput i x s).2 D) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [bInput, hi]

theorem Inv3_input (i : Fin 2) (x : BatchInput P) (hs : Inv3 s) : Inv3 (bInput i x s).2 := by
  obtain ⟨msgs, h, -⟩ := bInput_eq s i x
  rw [h]
  exact hs

theorem Inv3_set (r : Option (Flight P)) (hs : Inv3 s) : Inv3 { s with rOut := r } := hs

end Frame

/-! ### The sender steps -/

/-- A sender step that commutes with filling in: deterministic on both sides. -/
theorem hsend_comm {Z : Type} (ν : PMF Z) (fill : BState P → Z → BState P) (tw : Bool)
    (s : BState P) (m : Flight P)
    (h : ∀ z, bSendOn tw (fill s z) m =
      ((bSendOn false s m).1, fill (bSendOn false s m).2 z)) :
    (ν.bind fun z => (pure (bSendOn tw (fill s z) m) : ProbComp (NetR P × BState P)).eval) =
      (pure (bSendOn false s m) : ProbComp (NetR P × BState P)).eval.bind
        fun x => ν.map fun z => (x.1, fill x.2 z) := by
  change (ν.bind fun z => PMF.pure (bSendOn tw (fill s z) m)) =
    (PMF.pure (bSendOn false s m)).bind fun x => ν.map fun z => (x.1, fill x.2 z)
  rw [PMF.pure_bind]
  simp only [h]
  rfl

/-- Outside flight 4, the tweak world's sender is the honest one, and it commutes with `fillΔ`. -/
theorem bSendOn_fillΔ (tw : Bool) (s : BState P) (m : Flight P) (hs : Inv3 s)
    (hm : ∀ f1 ρ, s.snd.phase = .wait3 f1 → m ≠ .f3 ρ) (D : {Δ : P.L // P.π Δ = 1}) :
    bSendOn tw (fillΔ s D) m = ((bSendOn false s m).1, fillΔ (bSendOn false s m).2 D) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  cases ph with
  | wait1 =>
    obtain ⟨h, rfl⟩ := hs
    cases m <;> cases tw <;> rfl
  | wait3 f1 =>
    obtain ⟨h, rfl⟩ := hs
    cases m with
    | f3 ρ => exact absurd rfl (hm f1 ρ rfl)
    | _ => cases tw <;> rfl
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => cases tw <;> rfl
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some st) (some f5) with _ | f6 <;>
          cases tw <;> simp [bSendOn, fillΔ, h6]
    | _ => cases tw <;> rfl
  | done => cases m <;> cases tw <;> rfl

/-- At flight 4 the tweak world's sender with `Δ₀ = D` is the honest one with `Δ₀ = D + Γ`. -/
theorem bSendOn_tweak_f3 (s : BState P) (f1 : P.Flight1) (ρ : P.Seed)
    (hph : s.snd.phase = .wait3 f1) (D : {Δ : P.L // P.π Δ = 1}) :
    bSendOn true (s.setΔ D) (.f3 ρ) =
      bSendOn false (s.setΔ (addΓ (s.T.gamma ρ) (gamma_even s.T ρ) D)) (.f3 ρ) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  subst hph
  rfl

variable [Nonempty {Δ : P.L // P.π Δ = 1}]

/-- **The sender step, eager against lazy**, for both worlds. -/
theorem hsend3 (tw : Bool) (s : BState P) (m : Flight P) (hs : Inv3 s) :
    ((𝒰 {Δ : P.L // P.π Δ = 1}).bind fun D =>
      (pure (bSendOn tw (fillΔ s D) m) : ProbComp (NetR P × BState P)).eval) =
      (lzSend3 s m).eval.bind fun x =>
        (𝒰 {Δ : P.L // P.π Δ = 1}).map fun D => (x.1, fillΔ x.2 D) := by
  by_cases hm : ∃ f1 ρ, s.snd.phase = .wait3 f1 ∧ m = .f3 ρ
  · obtain ⟨f1, ρ, hph, rfl⟩ := hm
    have hlz : lzSend3 s (.f3 ρ) = do
        let D ← ProbComp.uniform {Δ : P.L // P.π Δ = 1}
        return bSendOn false (s.setΔ D) (.f3 ρ) := by
      obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
      subst hph
      rfl
    have hfill : ∀ D, fillΔ s D = s.setΔ D := by
      obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
      subst hph
      exact fun _ => rfl
    have hlate : ∀ D, (bSendOn false (s.setΔ D) (.f3 ρ)).2.snd.phase.late := by
      obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
      subst hph
      exact fun _ => trivial
    have hR : ((lzSend3 s (.f3 ρ)).eval.bind fun x =>
        (𝒰 {Δ : P.L // P.π Δ = 1}).map fun D => (x.1, fillΔ x.2 D)) =
        (𝒰 {Δ : P.L // P.π Δ = 1}).bind fun D =>
          PMF.pure (bSendOn false (s.setΔ D) (.f3 ρ)) := by
      rw [hlz]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      refine congrArg _ (funext fun D => ?_)
      have h := fun D' => fillΔ_late (bSendOn false (s.setΔ D) (.f3 ρ)).2 D' (hlate D)
      simp only [h, Prod.mk.eta, map_fun_const]
    rw [hR]
    simp only [hfill]
    cases tw with
    | false => rfl
    | true =>
      change ((𝒰 {Δ : P.L // P.π Δ = 1}).bind fun D =>
        PMF.pure (bSendOn true (s.setΔ D) (.f3 ρ))) = _
      simp only [bSendOn_tweak_f3 s f1 ρ hph]
      exact unif_bind_equiv (addΓ (s.T.gamma ρ) (gamma_even s.T ρ))
        (fun D => PMF.pure (bSendOn false (s.setΔ D) (.f3 ρ)))
  · have hm' : ∀ f1 ρ, s.snd.phase = .wait3 f1 → m ≠ .f3 ρ :=
      fun f1 ρ hph hm₃ => hm ⟨f1, ρ, hph, hm₃⟩
    have hlz : lzSend3 s m = pure (bSendOn false s m) := by
      obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
      cases ph with
      | wait3 f1 =>
        cases m with
        | f3 ρ => exact absurd rfl (hm' f1 ρ rfl)
        | _ => rfl
      | _ => cases m <;> rfl
    rw [hlz]
    exact hsend_comm _ fillΔ tw s m (bSendOn_fillΔ tw s m hs hm')

/-- The lazy world keeps the invariant. -/
theorem Inv3_keep (s : BState P) (m : Flight P) (hs : Inv3 s) :
    ∀ x ∈ (lzSend3 s m).eval.support, Inv3 x.2 := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  intro x hx
  cases ph with
  | wait1 =>
    obtain ⟨h, rfl⟩ := hs
    cases m <;>
    · simp only [lzSend3, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact ⟨h, rfl⟩
  | wait3 f1 =>
    obtain ⟨h, rfl⟩ := hs
    cases m with
    | f3 ρ =>
      simp only [lzSend3, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      obtain ⟨D, -, rfl⟩ := hx
      trivial
    | _ =>
      simp only [lzSend3, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact ⟨h, rfl⟩
  | wait5 st =>
    cases m <;>
    · simp only [lzSend3, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact Inv3_late _ (bSendOn_late false _ _ trivial)
  | done =>
    cases m <;>
    · simp only [lzSend3, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      subst hx
      exact Inv3_late _ (bSendOn_late false _ _ trivial)
where
  Inv3_late (s : BState P) (h : s.snd.phase.late) : Inv3 s := by
    obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
    cases ph <;> first | exact h.elim | trivial

/-! ### The initial laws -/

section Init

variable [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins)

/-- The opening world's initial law is the lazy world's with the kernel. -/
theorem initOp_fillΔ :
    (initOp P encS).eval =
      (initOp P encS).eval.bind fun s => (𝒰 {Δ : P.L // P.π Δ = 1}).map (fillΔ s) := by
  simp only [initOp, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  refine congrArg _ (funext fun T => congrArg _ (funext fun K => congrArg _ (funext fun h => ?_)))
  exact sendCoinsS_redelta encS _

theorem initOp_Inv : ∀ s ∈ (initOp P encS).eval.support, Inv3 s := by
  intro s hs
  simp only [initOp, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, h, -, _, -, rfl⟩ := hs
  exact ⟨h, rfl⟩

end Init

/-! ### Step 3 -/

section Step3

variable [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- A deterministic bind world with the opening world's initial law is the lazy world. -/
theorem bindWorld_eq_Lz3 (tw : Bool) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (bindWorld P tw (initOp P encS)).run Y ρ = (Lz3 P encS).run Y ρ :=
  flat_run_eq (fun s m => pure (bSendOn tw s m)) lzSend3 Inv3 (𝒰 {Δ : P.L // P.π Δ = 1}) fillΔ
    (initOp P encS) (initOp P encS) fillΔ_rOut fillΔ_out fillΔ_set fillΔ_T
    (fun s z _ => fillΔ_gate s z) (fun i x s z _ => fillΔ_input s z i x)
    (fun i x s hs => Inv3_input s i x hs) (fun s r hs => Inv3_set s r hs) (hsend3 tw) Inv3_keep
    (initOp_fillΔ encS) (initOp_Inv encS) Y ρ

variable (P) in
/-- **Step 3, Tweak** (exact): the opening world and the tweak world give every program on the
routed interface, from every state of its wires, the same law. Both are the lazy world `Lz3`. -/
theorem step3 (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wop P encS).run Y ρ = (Wtw P encS).run Y ρ :=
  (bindWorld_eq_Lz3 encS false Y ρ).trans (bindWorld_eq_Lz3 encS true Y ρ).symm

end Step3

end EchoOT.BatchOTq.Receiver.Bind
