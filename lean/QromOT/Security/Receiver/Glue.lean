module

public import QromOT.Security.Receiver.Rows.Worlds
public import QromOT.Security.Receiver.Hidden.Salt

/-!
# The glue between steps 4 and 5 (exact)

The rows worker ends at `Rows.Wrows P encS univ`; the hidden worker starts at `Hidden.Wend P R` for
an admissible rows part `R`. This file defines the actual rows part and proves that the two worlds
give every program the same law.

## The rows part

`rowsPart P encS`: its coin is `(D₀, D₁, enc)`, drawn as `Wrows`' lazy flight 4 draws them (two
uniform offsets, then `samplePi encS`). Its packet is the one `Wrows univ` sends:
`(η, D₀, D₁, univCt T f1 r ρ D₀ D₁ enc)`, where row `i` encrypts the labels `rᵢ + a Γ(T, ρ)`
(`rowsCt_univ`: this is `Rows.rowsCt univ`, whatever its `Δ₀` argument). It reads `T` only at
`setupRow`, `setupShared`, `addrH`, `addrF` and `tweakExp` (`rowsPart_admissible`).

## The route

* `rows_eager` (`Rows.row_run_eq`, the kernel of `Rows.lazy_step` run backwards): `Wrows univ` is
  the eager world `WrowsE`, whose flight 4 uses the init coins `r`, `D₀`, `D₁`, `enc` in place of
  fresh ones (and stores `encDflt encS` as the encryption coins afterwards, as `Wrows` does).
* `eager_end` (`QMachine.run_eq_of_rel`): `WrowsE` is `Wend (rowsPart P encS)`. The relation
  `RelF` matches the fields of the two states; it is not a function either way, because `Wrows`
  forgets the encryption coins and the digest coin at flight 4 and never records flight 5, while
  `Wend` forgets flight 1 and flight 3 at flight 4. The phases match as `wait1 ↔ wait1`,
  `wait3 f1 ↔ wait3 f1`, `wait5 f1 f4 Δ ↔ wait5` (with `Δ` the core's coin), `done ↔ done`.
  - The core's coin `Δ` is `Wrows`' init coin `Δ₀`. At flight 4 `Wrows` stores `Δ₀ + Γ` as its
    coin and `(Δ₀ + Γ) + Γ = Δ₀` in its phase (characteristic 2, `delta_lazyCoins`); the tags and
    flight 6 are the honest ones for the labels `r` and this `Δ`, which are `tagsD r η T Δ ρ` and
    `f6D r ζ T Δ msgs f5` on the nose.
  - The base labels of the core are `Wrows`' labels `r`; the row ciphertexts of `Wrows univ` do not
    depend on `Δ₀` at all, so no `replace_label` is needed here.

## Main results

* `rowsPart`, `rowsPart_admissible`.
* `wrows_eq_wend`: `(Wrows P encS univ).run Y ρ = (Wend P (rowsPart P encS)).run Y ρ`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Glue

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.Bind (coinsAt3)
open QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Receiver.Hidden (RowsPart HState HPhase hSend hInput hNet hStep endF f6D
  Cend Wend kInit kInitE baseS xE mkH)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL xj yj tagsD)

open scoped BigOperators

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### The rows part -/

/-- The row ciphertexts of `Wrows univ`: row `i` encrypts the labels `rᵢ + a Γ(T, ρ)` at the keys
`Sender.key T f1 i`, with the offsets `P.offset D₀ D₁` and the coins `enc i`. -/
def univCt (T : P.Table) (f1 : P.Flight1) (r : P.Row → P.L) (ρ : P.Seed) (D₀ D₁ : P.Offset)
    (enc : P.Row → P.EncCoins) : P.Row → P.RowCt :=
  fun i => P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (fun a => r i + a • T.gamma ρ)
    (P.offset D₀ D₁) (enc i)

/-- `Rows.rowsCt univ` is `univCt`, whatever its `Δ₀`. -/
theorem rowsCt_univ (T : P.Table) (f1 : P.Flight1) (Δ₀ : P.L) (ρ : P.Seed) (r : P.Row → P.L)
    (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) :
    rowsCt Finset.univ T f1 Δ₀ (T.gamma ρ) r D₀ D₁ enc = univCt T f1 r ρ D₀ D₁ enc := by
  funext i
  simp only [rowsCt, univCt]
  congr 1
  funext a
  simp only [rowLabels, Finset.mem_univ, ite_true]

variable (P) in
/-- The coin of the rows part: the offsets `D₀`, `D₁` and the encryption coins. -/
abbrev RCoin : Type := P.Offset × P.Offset × (P.Row → P.EncCoins)

variable (P) in
/-- **The rows part of `Wrows univ`.** Its coin `(D₀, D₁, enc)` is drawn as `Wrows`' lazy flight 4
draws it; its packet is `(η, D₀, D₁, univCt T f1 r ρ D₀ D₁ enc)`. -/
noncomputable def rowsPart [Nonempty P.Offset] (encS : ProbComp P.EncCoins) : RowsPart P where
  Coin := RCoin P
  coinS := do
    let D₀ ← ProbComp.uniform P.Offset
    let D₁ ← ProbComp.uniform P.Offset
    let enc ← samplePi encS
    return (D₀, D₁, enc)
  pkt T r η ξ f1 ρ := (η, ξ.1, ξ.2.1, univCt T f1 r ρ ξ.1 ξ.2.1 ξ.2.2)

section Admissible

variable [Nonempty P.Offset] (encS : ProbComp P.EncCoins)

/-- **The rows part is admissible**: it reads the main table only at `setupRow`, `setupShared`,
`addrH`, `addrF` and `tweakExp`. -/
theorem rowsPart_admissible : (rowsPart P encS).Admissible := by
  intro T T' hT r η ξ f1 ρ
  have hS : ∀ i, T'.setup i = T.setup i := fun i => hT ⟨.setupRow, i⟩ (by simp) (by simp)
  have hSh : T'.shared = T.shared := hT ⟨.setupShared, ()⟩ (by simp) (by simp)
  have hH : ∀ i a t d, T'.addrH i a t d = T.addrH i a t d := fun i a t d =>
    hT ⟨.addrH, (i, a, t, d)⟩ (by simp) (by simp)
  have hF : ∀ i a z, T'.addrF i a z = T.addrF i a z := fun i a z =>
    hT ⟨.addrF, (i, a, z)⟩ (by simp) (by simp)
  have hG : T'.gamma ρ = T.gamma ρ := by
    simp only [Params.Table.gamma, Params.Table.tweakExp]
    rw [hT ⟨.tweakExp, ρ⟩ (by simp) (by simp)]
  have hK : ∀ i, Sender.key T' f1 i = Sender.key T f1 i := fun i => by
    funext a
    simp only [Sender.key, hH, hF]
  have hU : univCt T' f1 r ρ = univCt T f1 r ρ := by
    funext D₀ D₁ e i
    simp only [univCt, hK, hS, hSh, hG]
  show (η, ξ.1, ξ.2.1, univCt T' f1 r ρ ξ.1 ξ.2.1 ξ.2.2) =
    (η, ξ.1, ξ.2.1, univCt T f1 r ρ ξ.1 ξ.2.1 ξ.2.2)
  rw [hU]

end Admissible

/-! ### The eager rows world -/

section Eager

/-- **Eager flight 4 of `Wrows univ`**: `lazyF4 e0 (rowsCts encS univ)` with the init coins `r`,
`D₀`, `D₁` and `enc` in place of fresh ones. -/
def eagF4 (e0 : P.Row → P.EncCoins) (s : Rows.RState P) (f1 : P.Flight1) (ρ : P.Seed) :
    NetR P × Rows.RState P :=
  rPost4 s f1 ρ (lazyCoins e0 s ρ s.coins.r s.coins.D₀ s.coins.D₁)
    (s.coins.η, s.coins.D₀, s.coins.D₁,
      rowsCt Finset.univ s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) s.coins.r s.coins.D₀
        s.coins.D₁ s.coins.enc)

theorem eagF4_setLz (e0 : P.Row → P.EncCoins) (s : Rows.RState P) (f1 : P.Flight1) (ρ : P.Seed)
    (r : P.Row → P.L) (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) :
    eagF4 e0 { s with coins := setLz s.coins (r, D₀, D₁, enc) } f1 ρ =
      rPost4 s f1 ρ (lazyCoins e0 s ρ r D₀ D₁)
        (s.coins.η, D₀, D₁,
          rowsCt Finset.univ s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ enc) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  rfl

/-- The eager sender. -/
def eagSend (e0 : P.Row → P.EncCoins) :
    Rows.RState P → Flight P → ProbComp (NetR P × Rows.RState P) :=
  rSendWith fun s f1 ρ => pure (eagF4 e0 s f1 ρ)

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- **The eager rows world**: `Wrows univ` whose flight 4 uses the init coins. -/
noncomputable def WrowsE :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  rowWorld P (initR P encS) (eagSend (encDflt encS))

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] in
theorem hsend_eager (s : Rows.RState P) (m : Flight P) (hs : InvD s) :
    ((lzLaw encS).bind fun z => (eagSend (encDflt encS) (fillLz s z) m).eval) =
      (rSendWith (lazyF4 (encDflt encS) (rowsCts encS Finset.univ)) s m).eval.bind fun x =>
        (lzLaw encS).map fun z => (x.1, fillLz x.2 z) := by
  rcases f4_or s m with ⟨f1, ρ, hph, rfl⟩ | hm
  · have hph' : ∀ z, (fillLz s z).phase = .wait3 f1 := fun z => (lz_frame s z).2.2.2.2.trans hph
    simp only [eagSend, fun z => rSendWith_f4 (fun s f1 ρ => pure (eagF4 (encDflt encS) s f1 ρ))
      (fillLz s z) f1 ρ (hph' z), rSendWith_f4 _ s f1 ρ hph]
    have hfill : ∀ z, fillLz s z = { s with coins := setLz s.coins z } := by
      obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
      subst hph
      exact fun _ => rfl
    simp only [hfill, lzLaw, lazyF4, rowsCts, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
      fillLz_post4, map_fun_const, Function.comp_def, eagF4_setLz]
  · have hm' : ∀ z, ∀ f1 ρ, (fillLz s z).phase = .wait3 f1 → m ≠ .f3 ρ := fun z f1 ρ h =>
      hm f1 ρ ((lz_frame s z).2.2.2.2.symm.trans h)
    refine hsend_pure _ _ _ _ s m (rStep s m).1 (rStep s m).2 (rSendWith_step _ s m hm)
      (fun z => ?_)
    rw [eagSend, rSendWith_step _ _ m (hm' z), fillLz_step s m hs hm z]

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] in
theorem InvD_keep_univ (s : Rows.RState P) (m : Flight P) (hs : InvD s) :
    ∀ x ∈ (rSendWith (lazyF4 (encDflt encS) (rowsCts encS Finset.univ)) s m).eval.support,
      InvD x.2 := by
  rcases f4_or s m with ⟨f1, ρ, hph, rfl⟩ | hm
  · rw [rSendWith_f4 _ s f1 ρ hph]
    intro x hx
    simp only [lazyF4, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hx
    trivial
  · rw [rSendWith_step _ s m hm]
    intro x hx
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    exact InvD_step s m hs

/-- **Eager coins** (exact): `Wrows univ` and the eager world give every program the same law. -/
theorem rows_eager (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wrows P encS Finset.univ).run Y ρ = (WrowsE P encS).run Y ρ :=
  (row_run_eq _ _ InvD (lzLaw encS) fillLz (initR P encS) (initR P encS)
    (fun s z => (lz_frame s z).1) (fun s z => (lz_frame s z).2.1) fillLz_set
    (fun s z => (lz_frame s z).2.2.1) (fun s z _ => (lz_frame s z).2.2.2.1)
    (fun i x s z _ => fillLz_input i x s z) InvD_input (fun _ _ hs => hs) (hsend_eager encS)
    (InvD_keep_univ encS) (initR_lazy encS) (initR_InvD encS) Y ρ).symm

end Eager

/-! ### The eager world is the rows-end world -/

section Rel

variable [Nonempty P.Offset] (encS : ProbComp P.EncCoins)

variable (P) in
/-- A core state of the rows-end world of `rowsPart`. -/
abbrev EState : Type := HState P (rowsPart P encS) (OddL P)

/-- The rows coin of a core state, as a triple. -/
abbrev EState.c (k : EState P encS) : RCoin P := k.ξ

/-- **The phases correspond**: `wait1 ↔ wait1` and `wait3 f1 ↔ wait3 f1`, where the digest coin, the
difference and the encryption coins are still `Wrows`' coins; `wait5 f1 f4 Δ ↔ wait5`, where `Δ` is
the core's coin; `done ↔ done`. -/
inductive PhRel (s : Rows.RState P) (k : EState P encS) : Prop
  | wait1 (hs : s.phase = .wait1) (hk : k.phase = .wait1) (hd : s.dig = some k.h)
      (hx : s.coins.Δ₀ = k.x) (he : s.coins.enc = (k.c).2.2)
  | wait3 (f1 : P.Flight1) (hs : s.phase = .wait3 f1) (hk : k.phase = .wait3 f1)
      (hd : s.dig = some k.h) (hx : s.coins.Δ₀ = k.x) (he : s.coins.enc = (k.c).2.2)
  | wait5 (f1 : P.Flight1) (f4 : P.Flight4) (Δ : OddL P) (hs : s.phase = .wait5 f1 f4 Δ)
      (hk : k.phase = .wait5) (hx : Δ = k.x)
  | done (f1 : P.Flight1) (Δ : OddL P) (f5 : P.Flight5) (msgs : P.Pairs)
      (hs : s.phase = .done f1 Δ) (hk : k.phase = .done f5 msgs)

/-- **The relation of the core states.** -/
structure Rel (s : Rows.RState P) (k : EState P encS) : Prop where
  hr : k.r = s.coins.r
  hη : k.η = s.coins.η
  hD₀ : (k.c).1 = s.coins.D₀
  hD₁ : (k.c).2.1 = s.coins.D₁
  hζ : k.ζ = s.coins.ζ
  hmsgs : k.msgs = s.msgs
  hout : k.out = s.out
  hHb : k.Hb = s.Hb
  hrOut : k.rOut = s.rOut
  ph : PhRel encS s k

/-- **The relation of the states**: both tables of `Wend` are `Wrows`' table, and the cores are
related. -/
def RelF (s : Rows.RState P) (f : SaltFlat.FState P (EState P encS)) : Prop :=
  f.cur = s.T ∧ f.spare = s.T ∧ Rel encS s f.core

omit [Nonempty P.Offset] in
/-- `Δ` after a lazy flight 4 is the coin `Δ₀`: `(Δ₀ + Γ) + Γ = Δ₀` (characteristic 2). -/
theorem delta_lazyCoins (e0 : P.Row → P.EncCoins) (s : Rows.RState P) (ρ : P.Seed)
    (r : P.Row → P.L) (D₀ D₁ : P.Offset) :
    Sender.delta s.T (lazyCoins e0 s ρ r D₀ D₁) ρ = s.coins.Δ₀.1 := by
  simp only [Sender.delta, lazyCoins, coinsAt3, ite_true, add_assoc, add_self_eq_zero_of_zmod2,
    add_zero]

omit [Nonempty P.Offset] in
/-- The tags after an eager flight 4 are the rows-end core's, `tagsD r η T Δ ρ`. -/
theorem tags_lazyCoins (e0 : P.Row → P.EncCoins) (s : Rows.RState P) (ρ : P.Seed) :
    Sender.tags s.T (lazyCoins e0 s ρ s.coins.r s.coins.D₀ s.coins.D₁) ρ =
      tagsD s.coins.r s.coins.η s.T s.coins.Δ₀.1 ρ := by
  funext j v
  simp only [Sender.tags, tagsD, delta_lazyCoins, xj]
  rfl

/-- **A sender step keeps the relation**, with equal replies. -/
theorem send_rel (s : Rows.RState P) (k : EState P encS) (h : Rel encS s k) (m : Flight P) :
    (rSendC (eagF4 (encDflt encS)) s m).1 = (hSend (endF P) s.T k m).1 ∧
      Rel encS (rSendC (eagF4 (encDflt encS)) s m).2 (hSend (endF P) s.T k m).2 := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  obtain ⟨r, η, ⟨D₀, D₁, enc⟩, ζ, x, msgs', ph', out', Hb', hd, rOut'⟩ := k
  obtain ⟨hr, hη, hD₀, hD₁, hζ, hmsgs, hout, hHb, hrOut, hph⟩ := h
  dsimp only at hr hη hD₀ hD₁ hζ hmsgs hout hHb hrOut
  subst hr hη hD₀ hD₁ hζ hmsgs hout hHb hrOut
  cases hph with
  | wait1 hs hk hd' hx he =>
    dsimp only at hs hk hd' hx he
    subst hs hk hd' hx he
    cases m with
    | f1 f1 => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .wait3 f1 rfl rfl rfl rfl rfl⟩⟩
    | _ => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .wait1 rfl rfl rfl rfl rfl⟩⟩
  | wait3 f1 hs hk hd' hx he =>
    dsimp only at hs hk hd' hx he
    subst hs hk hd' hx he
    cases m with
    | f3 ρ =>
      have hg := tags_lazyCoins (encDflt encS)
        ⟨c, msgs', .wait3 f1, out', T, Hb', some hd, rOut'⟩ ρ
      have hc := rowsCt_univ T f1 (c.Δ₀.1 + T.gamma ρ) ρ c.r c.D₀ c.D₁ c.enc
      dsimp only at hg
      simp only [rSendC, eagF4, rPost4, hSend, hg, hc]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .wait5 _ _ _ rfl rfl (Subtype.ext (delta_lazyCoins _ _ _ _ _ _))⟩⟩
    | _ => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .wait3 f1 rfl rfl rfl rfl rfl⟩⟩
  | wait5 f1 f4 Δ hs hk hx =>
    dsimp only at hs hk hx
    subst hs hk hx
    cases m with
    | f5 f5 =>
      cases msgs' with
      | none => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          .wait5 _ _ _ rfl rfl rfl⟩⟩
      | some ms => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          .done _ _ _ _ rfl rfl⟩⟩
    | _ => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .wait5 _ _ _ rfl rfl rfl⟩⟩
  | done f1 Δ f5 ms hs hk =>
    dsimp only at hs hk
    subst hs hk
    cases m <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .done _ _ _ _ rfl rfl⟩⟩

/-- The phase relation depends only on the phases, the digest coins, the coins, the core's coin and
the rows coin. -/
theorem PhRel.congr {s s' : Rows.RState P} {k k' : EState P encS} (h : PhRel encS s k)
    (h1 : s'.phase = s.phase) (h2 : s'.dig = s.dig) (h3 : s'.coins = s.coins)
    (h4 : k'.phase = k.phase) (h5 : k'.h = k.h) (h6 : k'.x = k.x) (h7 : k'.c = k.c) :
    PhRel encS s' k' := by
  cases h with
  | wait1 hs hk hd hx he =>
    exact .wait1 (h1.trans hs) (h4.trans hk) (by rw [h2, h5]; exact hd) (by rw [h3, h6]; exact hx)
      (by rw [h3, h7]; exact he)
  | wait3 f1 hs hk hd hx he =>
    exact .wait3 f1 (h1.trans hs) (h4.trans hk) (by rw [h2, h5]; exact hd)
      (by rw [h3, h6]; exact hx) (by rw [h3, h7]; exact he)
  | wait5 f1 f4 Δ hs hk hx => exact .wait5 f1 f4 Δ (h1.trans hs) (h4.trans hk) (hx.trans h6.symm)
  | done f1 Δ f5 ms hs hk => exact .done f1 Δ f5 ms (h1.trans hs) (h4.trans hk)

/-- Setting the corrupted receiver's flight on both sides keeps the relation. -/
theorem Rel.setROut {s : Rows.RState P} {k : EState P encS} (h : Rel encS s k)
    (m : Option (Flight P)) : Rel encS { s with rOut := m } { k with rOut := m } :=
  ⟨h.hr, h.hη, h.hD₀, h.hD₁, h.hζ, h.hmsgs, h.hout, h.hHb, rfl,
    h.ph.congr encS rfl rfl rfl rfl rfl rfl rfl⟩

/-- Setting the sender's input on both sides keeps the relation. -/
theorem Rel.setMsgs {s : Rows.RState P} {k : EState P encS} (h : Rel encS s k)
    (m : Option P.Pairs) : Rel encS { s with msgs := m } { k with msgs := m } :=
  ⟨h.hr, h.hη, h.hD₀, h.hD₁, h.hζ, rfl, h.hout, h.hHb, h.hrOut,
    h.ph.congr encS rfl rfl rfl rfl rfl rfl rfl⟩

/-- **A party input keeps the relation**, with equal replies. -/
theorem input_rel (i : Fin 2) (x : BatchInput P) (s : Rows.RState P) (k : EState P encS)
    (h : Rel encS s k) :
    (rInput i x s).1 = (hInput i x k).1 ∧ Rel encS (rInput i x s).2 (hInput i x k).2 := by
  rcases fin_two_cases i with rfl | rfl
  · cases x with
    | send ms =>
      rcases hs : s.msgs with _ | ms'
      · have hk : k.msgs = none := h.hmsgs.trans hs
        have e1 : rInput 0 (.send ms) s = (none, { s with msgs := some ms }) := by
          simp [rInput, hs]
        have e2 : hInput 0 (.send ms) k = (none, { k with msgs := some ms }) := by
          simp [hInput, hk]
        rw [e1, e2]
        exact ⟨rfl, h.setMsgs encS _⟩
      · have hk : k.msgs = some ms' := h.hmsgs.trans hs
        have e1 : rInput 0 (.send ms) s = (none, s) := by simp [rInput, hs]
        have e2 : hInput 0 (.send ms) k = (none, k) := by simp [hInput, hk]
        rw [e1, e2]
        exact ⟨rfl, h⟩
    | choose σ => exact ⟨rfl, h⟩
    | query => exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

/-- **A classical network call keeps the relation**, with equal replies. -/
theorem net_rel (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : Rows.RState P) (k : EState P encS)
    (h : Rel encS s k) :
    (rNetC (eagF4 (encDflt encS)) q s).1 = (hNet (endF P) s.T q k).1 ∧
      Rel encS (rNetC (eagF4 (encDflt encS)) q s).2 (hNet (endF P) s.T q k).2 := by
  rcases q with i | i | ⟨i, m⟩ | c
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : s.rOut with _ | m
      · have hk : k.rOut = none := h.hrOut.trans hr
        simp only [rNetC, hNet, ↓reduceIte, hr, hk]
        exact ⟨by trivial, h⟩
      · have hk : k.rOut = some m := h.hrOut.trans hr
        simp only [rNetC, hNet, ↓reduceIte, hr, hk]
        exact send_rel encS s k h m
    · exact ⟨rfl, h⟩
  · rcases fin_two_cases i with rfl | rfl
    · exact ⟨h.hout.symm, h⟩
    · exact ⟨h.hrOut.symm, h⟩
  · rcases fin_two_cases i with rfl | rfl
    · exact ⟨rfl, h⟩
    · exact send_rel encS _ _ (h.setROut encS (some m)) m
  · exact absurd rfl (hq c)

omit [Nonempty P.Offset] in
/-- The eager sender keeps the main table. -/
theorem rSendC_T (e0 : P.Row → P.EncCoins) (s : Rows.RState P) (m : Flight P) :
    (rSendC (eagF4 e0) s m).2.T = s.T := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> cases m <;> cases msgs <;> rfl

omit [Nonempty P.Offset] in
/-- A party input keeps the main table. -/
theorem rInput_T (i : Fin 2) (x : BatchInput P) (s : Rows.RState P) :
    (rInput i x s).2.T = s.T := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases x <;> cases msgs <;> rfl
  · rfl

omit [Nonempty P.Offset] in
/-- A classical network call keeps the main table. -/
theorem rNetC_T (e0 : P.Row → P.EncCoins) (q : NetQ P) (s : Rows.RState P) :
    (rNetC (eagF4 e0) q s).2.T = s.T := by
  rcases q with i | i | ⟨i, m⟩ | c
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : s.rOut with _ | m
      · simp only [rNetC, ↓reduceIte, hr]
      · simp only [rNetC, ↓reduceIte, hr]
        exact rSendC_T e0 s m
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · exact rSendC_T e0 _ m
  · rfl

/-! ### The machines -/

variable (P) in
/-- The type of the worlds. -/
abbrev WM : Type 1 :=
  QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P)

omit [Nonempty P.Offset] in
/-- The step hypothesis of `QMachine.run_eq_of_rel` for two activations that return values. -/
theorem rel_pure {M₁ M₂ : WM P} (Rl : M₁.State → M₂.State → Prop) (q : SaltFlat.RQ P)
    (s₁ : M₁.State) (s₂ : M₂.State) (x₁ : RSpec P q × M₁.State) (x₂ : RSpec P q × M₂.State)
    (h₁ : (M₁.handle q).run s₁ = pure x₁) (h₂ : (M₂.handle q).run s₂ = pure x₂)
    (hx : x₁.1 = x₂.1) (hR : Rl x₁.2 x₂.2) {V β : Type} (g : (Empty ⊕ Empty) ⊕ RLend P q ↪ V)
    (k₁ : RSpec P q × M₁.State →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (k₂ : RSpec P q × M₂.State →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (hk : ∀ r s₁' s₂', Rl s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) :
    ProbOracleComp.simulate (wireMap g) ((M₁.handle q).run s₁) >>= k₁ =
      ProbOracleComp.simulate (wireMap g) ((M₂.handle q).run s₂) >>= k₂ := by
  rw [h₁, h₂, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_pure, pure_bind, pure_bind]
  obtain ⟨a₁, t₁⟩ := x₁
  obtain ⟨a₂, t₂⟩ := x₂
  dsimp only at hx hR
  subst hx
  exact hk _ _ _ hR

omit [Nonempty P.Offset] in
/-- The step hypothesis of `QMachine.run_eq_of_rel` for two activations that make the same device
call and keep their related states. -/
theorem rel_query {M₁ M₂ : WM P} (Rl : M₁.State → M₂.State → Prop) (q : SaltFlat.RQ P)
    (s₁ : M₁.State) (s₂ : M₂.State) {γ : Type}
    (X : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P q) (fun _ : Empty => Empty)
      OracleSpec.empty) γ) (a : RSpec P q)
    (h₁ : (M₁.handle q).run s₁ = X >>= fun _ => pure (a, s₁))
    (h₂ : (M₂.handle q).run s₂ = X >>= fun _ => pure (a, s₂))
    (hR : Rl s₁ s₂) {V β : Type} (g : (Empty ⊕ Empty) ⊕ RLend P q ↪ V)
    (k₁ : RSpec P q × M₁.State →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (k₂ : RSpec P q × M₂.State →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (hk : ∀ r s₁' s₂', Rl s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) :
    ProbOracleComp.simulate (wireMap g) ((M₁.handle q).run s₁) >>= k₁ =
      ProbOracleComp.simulate (wireMap g) ((M₂.handle q).run s₂) >>= k₂ := by
  rw [h₁, h₂, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind, bind_assoc, bind_assoc]
  refine bind_congr fun _ => ?_
  rw [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_pure, pure_bind, pure_bind]
  exact hk _ _ _ hR

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt]
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The initial state of `Wend` matched with an initial state of `Wrows`. -/
noncomputable def toF0 (s : Rows.RState P) : SaltFlat.FState P (EState P encS) :=
  ⟨mkH (s.coins.r, s.coins.η, ((s.coins.D₀, s.coins.D₁, s.coins.enc) : RCoin P), s.Hb,
    s.dig.getD 0) s.coins.Δ₀ s.coins.ζ, s.T, s.T⟩

/-- **The initial laws**: `Wend`'s is the image of `Wrows`' under `toF0`. -/
theorem wend_init :
    (Wend P (rowsPart P encS)).init.eval = (initR P encS).eval.map (toF0 encS) := by
  simp only [Wend, SaltFlat.oneWorld, SaltFlat.flatMachine, SaltFlat.initOne, kInitE, kInit,
    baseS, xE, rowsPart, initR, sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  simp only [PMF.bind_comm (𝒰 P.Table)]
  simp only [PMF.bind_comm (𝒰 P.BindTable)]
  simp only [PMF.bind_comm (𝒰 (BitVec P.wb))]
  simp only [PMF.bind_comm (𝒰 {Δ : P.L // P.π Δ = 1})]
  rfl

/-- The initial states of `Wrows`. -/
theorem initR_support (s : Rows.RState P) (hs : s ∈ (initR P encS).eval.support) :
    ∃ sc T K h, s = ⟨sc, none, .wait1, none, T, K, some h, none⟩ := by
  simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨T, -, K, -, h, -, sc, -, rfl⟩ := hs
  exact ⟨sc, T, K, h, rfl⟩

/-- **The eager world is the rows-end world** (exact). -/
theorem eager_end (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (WrowsE P encS).run Y ρ = (Wend P (rowsPart P encS)).run Y ρ := by
  refine QMachine.run_eq_of_rel (WrowsE P encS) (Wend P (rowsPart P encS)) (RelF encS) ?_ ?_ Y ρ
  · intro q (s : Rows.RState P) (f : SaltFlat.FState P (EState P encS)) hsf V β g k₁ k₂ hk
    obtain ⟨k, cur, spare⟩ := f
    obtain ⟨hc, hsp, hr⟩ := hsf
    dsimp only at hc hsp hr
    subst hc hsp
    have hone : ∀ q, SaltFlat.flatStep (Cend P (rowsPart P encS)) q ⟨k, s.T, s.T⟩ =
        ((hStep (endF P) q s.T k).1, ⟨(hStep (endF P) q s.T k).2, s.T, s.T⟩) := fun q =>
      SaltFlat.flatStep_one _ q k s.T
    rcases q with ⟨i, x⟩ | y | q
    · obtain ⟨h1, h2⟩ := input_rel encS i x s k hr
      exact rel_pure (M₁ := WrowsE P encS) (M₂ := Wend P (rowsPart P encS)) (RelF encS)
        (.inl (i, x)) s ⟨k, s.T, s.T⟩ (rInput i x s)
        ((hInput i x k).1, ⟨(hInput i x k).2, s.T, s.T⟩) rfl (congrArg pure (hone _)) h1
        ⟨(rInput_T i x s).symm, (rInput_T i x s).symm, h2⟩ g k₁ k₂ hk
    · exact rel_pure (M₁ := WrowsE P encS) (M₂ := Wend P (rowsPart P encS)) (RelF encS)
        (.inr (.inl y)) s ⟨k, s.T, s.T⟩ (.inl none, s) (.inl none, ⟨k, s.T, s.T⟩) rfl
        (congrArg pure (hone _)) rfl ⟨rfl, rfl, hr⟩ g k₁ k₂ hk
    · have hnet : ∀ q : NetQ P, (∀ c, q ≠ .ro c) →
          ((WrowsE P encS).handle (.inr (.inr q))).run s =
            pure (Sum.inr (rNetC (eagF4 (encDflt encS)) q s).1,
              (rNetC (eagF4 (encDflt encS)) q s).2) := by
        intro q hq
        have h : ((WrowsE P encS).handle (.inr (.inr q))).run s =
            (fun r => (Sum.inr r.1, r.2)) <$>
              ProbOracleComp.sample (rNetP (eagSend (encDflt encS)) q s) := by
          rcases q with i | i | ⟨i, m⟩ | c
          · rfl
          · rfl
          · rfl
          · exact absurd rfl (hq c)
        rw [h, eagSend, rNetP_pure, ProbOracleComp.sample_pure, map_pure]
      have hnet' : ∀ q : NetQ P, (∀ c, q ≠ .ro c) →
          ((Wend P (rowsPart P encS)).handle (.inr (.inr q))).run ⟨k, s.T, s.T⟩ =
            pure ((hStep (endF P) (.inr (.inr q)) s.T k).1,
              ⟨(hStep (endF P) (.inr (.inr q)) s.T k).2, s.T, s.T⟩) := by
        intro q hq
        refine Eq.trans (b := pure (SaltFlat.flatStep (Cend P (rowsPart P encS)) (.inr (.inr q))
          ⟨k, s.T, s.T⟩)) ?_ (congrArg pure (hone _))
        rcases q with i | i | ⟨i, m⟩ | c
        · rfl
        · rfl
        · rfl
        · exact absurd rfl (hq c)
      have hcl : ∀ (q : NetQ P) (hq : ∀ c, q ≠ .ro c)
          (g : (Empty ⊕ Empty) ⊕ RLend P (.inr (.inr q)) ↪ V)
          (k₁ : RSpec P (.inr (.inr q)) × Rows.RState P →
            ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
          (k₂ : RSpec P (.inr (.inr q)) × SaltFlat.FState P (EState P encS) →
            ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β),
          (∀ r s₁' s₂', RelF encS s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
          ProbOracleComp.simulate (wireMap g) (((WrowsE P encS).handle (.inr (.inr q))).run s) >>=
              k₁ =
            ProbOracleComp.simulate (wireMap g)
              (((Wend P (rowsPart P encS)).handle (.inr (.inr q))).run ⟨k, s.T, s.T⟩) >>= k₂ := by
        intro q hq g k₁ k₂ hk
        obtain ⟨h1, h2⟩ := net_rel encS q hq s k hr
        exact rel_pure (M₁ := WrowsE P encS) (M₂ := Wend P (rowsPart P encS)) (RelF encS)
          (.inr (.inr q)) s ⟨k, s.T, s.T⟩ _ _ (hnet q hq) (hnet' q hq) (congrArg Sum.inr h1)
          ⟨(rNetC_T _ q s).symm, (rNetC_T _ q s).symm, h2⟩ g k₁ k₂ hk
      rcases q with i | i | ⟨i, m⟩ | c
      · exact hcl _ (fun c h => by cases h) g k₁ k₂ hk
      · exact hcl _ (fun c h => by cases h) g k₁ k₂ hk
      · exact hcl _ (fun c h => by cases h) g k₁ k₂ hk
      · rcases c with _ | _
        · exact rel_query (M₁ := WrowsE P encS) (M₂ := Wend P (rowsPart P encS)) (RelF encS)
            (.inr (.inr (.ro .mainQuery))) s ⟨k, s.T, s.T⟩ _ (.inr none) rfl rfl ⟨rfl, rfl, hr⟩
            g k₁ k₂ hk
        · exact rel_query (M₁ := WrowsE P encS) (M₂ := Wend P (rowsPart P encS)) (RelF encS)
            (.inr (.inr (.ro .bindQuery))) s ⟨k, s.T, s.T⟩ _ (.inr none) rfl
            (by show SaltFlat.bindAct k.Hb _ = _; rw [hr.hHb]; rfl) ⟨rfl, rfl, hr⟩ g k₁ k₂ hk
  · refine ⟨(initR P encS).eval.map fun s : Rows.RState P => (s, toF0 encS s), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      obtain ⟨sc, T, K, h, rfl⟩ := initR_support encS s hs
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .wait1 rfl rfl rfl rfl rfl⟩⟩
    · exact ((PMF.map_comp (fun s : Rows.RState P => (s, toF0 encS s)) (initR P encS).eval
        Prod.fst).trans (PMF.map_id (initR P encS).eval)).symm
    · exact (wend_init encS).trans (PMF.map_comp (fun s : Rows.RState P => (s, toF0 encS s))
        (initR P encS).eval Prod.snd).symm

/-- **The glue** (exact): the rows world `univ` and the rows-end world of `rowsPart` give every
program on the routed interface, from every state of its wires, the same law. -/
theorem wrows_eq_wend (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wrows P encS Finset.univ).run Y ρ = (Wend P (rowsPart P encS)).run Y ρ :=
  (rows_eager encS Y ρ).trans (eager_end encS Y ρ)

end Rel

end QromOT.BatchOTq.Receiver.Glue
