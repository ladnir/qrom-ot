module

public import EchoOT.BatchOTq.Receiver.Rows.Kernel
public import EchoOT.BatchOTq.Receiver.Bind.Uniform

/-!
# Step 4: the row worlds

The worlds of step 4 are row worlds (`rowWorld`) with the initial law `initR` of the tweak world.
They differ only in the sender's flight 4.

* `WrecE`: `Wrec` whose sender, at flight 4, stores the constant `encDflt encS` in place of the
  encryption coins it used (`erase_step`). The coins are not read after flight 4; forgetting them
  lets the row steps compare the flight-4 activation of two worlds statistically.
* `Wrows P encS R`: **lazy coins and the rows family.** At flight 4 the sender draws fresh `r`,
  `D₀`, `D₁` and encryption coins (`lazyF4`), and encrypts the labels `rowLabels R`: for `i ∈ R`
  `rᵢ + a Γ`, otherwise the tweak world's `rᵢ + a (Δ + Γ)`. The row ciphertexts are
  `rowsCt R T f1 (Δ + Γ) Γ r D₀ D₁ enc`. The tags and flight 6 are the honest ones with `Δ`
  (`rPost4`). `lazy_step`: `WrecE` and `Wrows P encS ∅` give every program the same law.
* `Wmid P encS H R i`: `Wrows P encS R` in which the ciphertext of row `i` has its tail at the
  branch `hstar H T f1 i` replaced by a uniform `v : H.Tail` (`RowHiding.replaceTail`).

`RowHiding` is copied unchanged from the old model-free `Receiver/Steps.lean`.

## Main results

* `Wtw_eq_Wrows_empty`: `Bind.Wtw` and `Wrows P encS ∅` give every program the same law.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability EchoOT.BatchOTq.Receiver.Bind

open scoped BigOperators

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### Deterministic sender steps -/

/-- A sender step that is `pure` on both sides and commutes with filling in. -/
theorem hsend_pure {Z : Type} (ν : PMF Z) (fill : RState P → Z → RState P)
    (send₁ send₂ : RState P → Flight P → ProbComp (NetR P × RState P)) (s : RState P)
    (m : Flight P) (a : NetR P) (b : RState P) (h₂ : send₂ s m = pure (a, b))
    (h₁ : ∀ z, send₁ (fill s z) m = pure (a, fill b z)) :
    (ν.bind fun z => (send₁ (fill s z) m).eval) =
      (send₂ s m).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z) := by
  rw [h₂]
  simp only [h₁, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- The honest sender step outside flight 4 (its flight-4 step does nothing). -/
def rStep (s : RState P) (m : Flight P) : NetR P × RState P :=
  rSendC (fun s _ _ => (none, s)) s m

/-- Outside flight 4, every `rSendWith` is the honest step. -/
theorem rSendWith_step (act : RState P → P.Flight1 → P.Seed → ProbComp (NetR P × RState P))
    (s : RState P) (m : Flight P) (hm : ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ) :
    rSendWith act s m = pure (rStep s m) :=
  (rSendWith_eq act _ s m hm).trans (rSendWith_pure _ s m)

/-- Flight 4 or not. -/
theorem f4_or (s : RState P) (m : Flight P) :
    (∃ f1 ρ, s.phase = .wait3 f1 ∧ m = .f3 ρ) ∨ ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ := by
  by_cases h : ∃ f1 ρ, s.phase = .wait3 f1 ∧ m = .f3 ρ
  · exact Or.inl h
  · exact Or.inr fun f1 ρ hph hm => h ⟨f1, ρ, hph, hm⟩

/-- Flight 6 does not read the encryption coins. -/
theorem flight6_enc (T : P.Table) (c : SendCoins P) (e : P.Row → P.EncCoins) (msgs : P.Pairs)
    (st : Option (P.Flight4 × P.L)) (m5 : Option P.Flight5) :
    Sender.flight6 T { c with enc := e } msgs st m5 = Sender.flight6 T c msgs st m5 := by
  cases st <;> cases m5 <;> rfl

/-! ### Forgetting the encryption coins after flight 4 -/

section Erase

/-- After flight 4, the encryption coins are replaced by `e0`. -/
def RState.erase (e0 : P.Row → P.EncCoins) (s : RState P) : RState P :=
  match s.phase with
  | .wait1 => s
  | .wait3 _ => s
  | _ => { s with coins := { s.coins with enc := e0 } }

/-- Flight 4 of `WrecE`: `recF4`, storing `e0` as the encryption coins. -/
def recF4E (e0 : P.Row → P.EncCoins) (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) :
    NetR P × RState P :=
  rPost4 s f1 ρ { coinsAt3 true s.T ρ s.coins with enc := e0 }
    (Sender.packet s.T (coinsAt3 true s.T ρ s.coins) f1)

variable (e0 : P.Row → P.EncCoins)

theorem erase_send (s : RState P) (m : Flight P) :
    rSendC (recF4E e0) (s.erase e0) m =
      ((rSendC recF4 s m).1, (rSendC recF4 s m).2.erase e0) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => cases m <;> rfl
  | wait3 f1 => cases m <;> rfl
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6
        · simp [rSendC, rOnF5, RState.erase, flight6_enc, h6]
        · simp [rSendC, rOnF5, RState.erase, flight6_enc, h6]
    | _ => rfl
  | done f1 Δ => cases m <;> rfl

theorem erase_input (i : Fin 2) (x : BatchInput P) (s : RState P) :
    rInput i x (s.erase e0) = ((rInput i x s).1, (rInput i x s).2.erase e0) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [rInput, hi]

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- `Wrec` storing `e0` as the encryption coins from flight 4 on. -/
noncomputable def WrecE :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  rowWorld P (initR P encS) (rSendWith fun s f1 ρ => pure (recF4E e0 s f1 ρ))

/-- **Forgetting the encryption coins** (exact). -/
theorem erase_step (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (WrecE P e0 encS).run Y ρ = (Wrec P encS).run Y ρ := by
  refine row_run_eq (rSendWith fun s f1 ρ => pure (recF4E e0 s f1 ρ)) recSend (fun _ => True)
    (PMF.pure ()) (fun s _ => s.erase e0) (initR P encS) (initR P encS) ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) ?_ (fun _ _ _ _ _ => trivial) ?_
    (fun _ _ => trivial) Y ρ
  · intro s _; obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s; cases ph <;> rfl
  · intro s _; obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s; cases ph <;> rfl
  · intro s _ r; obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s; cases ph <;> rfl
  · intro s _; obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s; cases ph <;> rfl
  · intro s _ _; obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s; cases ph <;> rfl
  · intro i x s _ _; exact erase_input e0 i x s
  · intro s m _
    refine hsend_pure (PMF.pure ()) (fun s _ => s.erase e0)
      (rSendWith fun s f1 ρ => pure (recF4E e0 s f1 ρ)) recSend s m (rSendC recF4 s m).1
          (rSendC recF4 s m).2
      (rSendWith_pure recF4 s m) (fun _ => ?_)
    rw [rSendWith_pure, erase_send]
  · simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.pure_map]
    rfl

end Erase

/-! ### The rows family -/

/-- The labels of row `i`: for `i ∈ R`, `rᵢ + a Γ`; otherwise `rᵢ + a Δ₀`. -/
def rowLabels (R : Finset P.Row) (Δ₀ Γ : P.L) (r : P.Row → P.L) (i : P.Row) : ZMod 2 → P.L :=
  fun a => if i ∈ R then r i + a • Γ else r i + a • Δ₀

/-- **The row ciphertexts of flight 4** in the rows world `R`: row `i` encrypts `rowLabels R` at
the keys `Sender.key T f1 i`, with the offsets `P.offset D₀ D₁` and the coins `enc i`. It reads
`T` only through `T.setup`, `T.shared` and the address oracles in `Sender.key`. -/
def rowsCt (R : Finset P.Row) (T : P.Table) (f1 : P.Flight1) (Δ₀ Γ : P.L) (r : P.Row → P.L)
    (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) : P.Row → P.RowCt :=
  fun i => P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (rowLabels R Δ₀ Γ r i)
    (P.offset D₀ D₁) (enc i)

/-- The coins after a lazy flight 4: `coinsAt3 true` (`Δ₀ := Δ + Γ`), the fresh `r`, `D₀`, `D₁`,
and `e0` in place of the encryption coins. -/
def lazyCoins (e0 : P.Row → P.EncCoins) (s : RState P) (ρ : P.Seed) (r : P.Row → P.L)
    (D₀ D₁ : P.Offset) : SendCoins P :=
  { coinsAt3 true s.T ρ s.coins with r := r, D₀ := D₀, D₁ := D₁, enc := e0 }

/-- A sampler of the row ciphertexts, from the state, flight 1, flight 3, `r`, `D₀`, `D₁`. -/
abbrev CtSampler (P : Params) : Type :=
  RState P → P.Flight1 → P.Seed → (P.Row → P.L) → P.Offset → P.Offset → ProbComp (P.Row → P.RowCt)

/-- **A lazy flight 4**: draw `r`, `D₀`, `D₁`, then the row ciphertexts with `cts`; send the
packet `(η, D₀, D₁, ct)` and the honest tags with `Δ`. -/
noncomputable def lazyF4 [Nonempty P.Offset] (e0 : P.Row → P.EncCoins) (cts : CtSampler P)
    (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) : ProbComp (NetR P × RState P) := do
  let r ← ProbComp.uniform (P.Row → P.L)
  let D₀ ← ProbComp.uniform P.Offset
  let D₁ ← ProbComp.uniform P.Offset
  let ct ← cts s f1 ρ r D₀ D₁
  return rPost4 s f1 ρ (lazyCoins e0 s ρ r D₀ D₁) (s.coins.η, D₀, D₁, ct)

/-- The ciphertexts of the rows world `R`. -/
noncomputable def rowsCts (encS : ProbComp P.EncCoins) (R : Finset P.Row) : CtSampler P :=
  fun s f1 ρ r D₀ D₁ =>
    rowsCt R s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ <$> samplePi encS

/-- The constant encryption coins stored after flight 4. -/
noncomputable def encDflt (encS : ProbComp P.EncCoins) : P.Row → P.EncCoins :=
  fun _ => encS.eval.support_nonempty.some

/-! ### `RowHiding`, copied -/

/-- Copied unchanged from `RowHiding` in `lean/EchoOT/BatchOT/Receiver/Steps.lean` (model-free):
the row-ciphertext hiding of one branch, with the per-branch distance `dist` and its mean-square
bound `τ`. -/
structure RowHiding (P : Params) where
  Tail : Type
  [tailFintype : Fintype Tail]
  [tailNonempty : Nonempty Tail]
  replaceTail : ZMod 2 → P.RowCt → Tail → P.RowCt
  dist : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → (ZMod 2 → P.Offset) → ZMod 2 → ℝ
  dist_nonneg : ∀ A DU k D h, 0 ≤ dist A DU k D h
  dist_le_one : ∀ A DU k D h, dist A DU k D h ≤ 1
  test_le : ∀ A DU k μ D h (f : P.RowCt → ℝ), (∀ c, 0 ≤ f c) → (∀ c, f c ≤ 1) →
    |average P.encLaw (fun e => f (P.encrypt A DU k μ D e)) -
      average P.encLaw (fun e => 𝔼 v : Tail, f (replaceTail h (P.encrypt A DU k μ D e) v))| ≤
      dist A DU k D h
  replace_label : ∀ A DU k (μ μ' : ZMod 2 → P.L) D h e v, μ (h + 1) = μ' (h + 1) →
    replaceTail h (P.encrypt A DU k μ D e) v = replaceTail h (P.encrypt A DU k μ' D e) v
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  mean_sq : ∀ A DU (h : ZMod 2) (k : P.Key) (Ds : P.Offset),
    𝔼 x : P.Key, 𝔼 Dh : P.Offset,
      dist A DU (fun a => if a = h then x else k) (fun a => if a = h then Dh else Ds) h ^ 2 ≤ τ ^ 2

attribute [instance] RowHiding.tailFintype RowHiding.tailNonempty

/-- The mean distance of row `i` at branch `h`, over the offsets. -/
noncomputable def meanD (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row)
    (h : ZMod 2) : ℝ :=
  𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
    H.dist (T.setup i) T.shared (Sender.key T f1 i) (P.offset D₀ D₁) h

/-- **The score of row `i`**: the smaller mean distance, `min_h 𝔼_{D₀,D₁} dist(…, h)`. -/
noncomputable def score (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row) : ℝ :=
  min (meanD H T f1 i 0) (meanD H T f1 i 1)

/-- The branch at which the score is attained. -/
noncomputable def hstar (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row) : ZMod 2 :=
  if meanD H T f1 i 0 ≤ meanD H T f1 i 1 then 0 else 1

theorem meanD_hstar (H : RowHiding P) (T : P.Table) (f1 : P.Flight1) (i : P.Row) :
    meanD H T f1 i (hstar H T f1 i) = score H T f1 i := by
  unfold hstar score
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- The ciphertexts of the middle world: those of `R`, with the tail of row `i` at the branch
`hstar` replaced by a uniform `v`. -/
noncomputable def midCts (encS : ProbComp P.EncCoins) (H : RowHiding P) (R : Finset P.Row)
    (i : P.Row) : CtSampler P :=
  fun s f1 ρ r D₀ D₁ => do
    let enc ← samplePi encS
    let v ← ProbComp.uniform H.Tail
    let ct := rowsCt R s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ enc
    return Function.update ct i (H.replaceTail (hstar H s.T f1 i) (ct i) v)

section Family

variable (P) [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

/-- **The rows world `R`**: at flight 4 the sender draws `r`, `D₀`, `D₁` and the encryption
coins afresh and encrypts `rowLabels R`. -/
noncomputable def Wrows (R : Finset P.Row) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  rowWorld P (initR P encS) (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R)))

/-- **The middle world** of the step for row `i`: `Wrows R` with the tail of row `i` at the
branch `hstar` replaced by a uniform value. -/
noncomputable def Wmid (H : RowHiding P) (R : Finset P.Row) (i : P.Row) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  rowWorld P (initR P encS) (rSendWith (lazyF4 (encDflt encS) (midCts encS H R i)))

end Family

/-! ### Lazy coins: `WrecE` is `Wrows ∅` -/

section Lazy

variable [Nonempty P.Offset]

/-- The lazily drawn coins: `r`, `D₀`, `D₁` and the encryption coins. -/
abbrev LzCoins (P : Params) : Type :=
  (P.Row → P.L) × P.Offset × P.Offset × (P.Row → P.EncCoins)

/-- Their law. -/
noncomputable def lzLaw (encS : ProbComp P.EncCoins) : PMF (LzCoins P) :=
  (do
    let r ← ProbComp.uniform (P.Row → P.L)
    let D₀ ← ProbComp.uniform P.Offset
    let D₁ ← ProbComp.uniform P.Offset
    let enc ← samplePi encS
    return ((r, D₀, D₁, enc) : LzCoins P)).eval

/-- The coins with the lazy ones set to `z`. -/
def setLz (c : SendCoins P) (z : LzCoins P) : SendCoins P :=
  { c with r := z.1, D₀ := z.2.1, D₁ := z.2.2.1, enc := z.2.2.2 }

/-- The kernel: fresh lazy coins before flight 4, nothing afterwards. -/
def fillLz (s : RState P) (z : LzCoins P) : RState P :=
  match s.phase with
  | .wait1 => { s with coins := setLz s.coins z }
  | .wait3 _ => { s with coins := setLz s.coins z }
  | _ => s

/-- The invariant: before flight 4 the digest is a coin. -/
def InvD (s : RState P) : Prop :=
  match s.phase with
  | .wait1 => ∃ h, s.dig = some h
  | .wait3 _ => ∃ h, s.dig = some h
  | _ => True

/-- **The lazy coins can be drawn again**: `r`, `D₀`, `D₁` and the encryption coins are
independent of the other coins. -/
theorem sendCoinsS_relazy [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) {γ : Type} (k : SendCoins P → PMF γ) :
    (sendCoinsS P encS).eval.bind k =
      (sendCoinsS P encS).eval.bind fun c => (lzLaw encS).bind fun z => k (setLz c z) := by
  simp only [sendCoinsS, lzLaw, setLz, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.L))]
  simp only [PMF.bind_comm (𝒰 P.OutSalt)]

omit [Nonempty P.Offset] in
theorem lz_frame (s : RState P) (z : LzCoins P) :
    (fillLz s z).rOut = s.rOut ∧ (fillLz s z).out = s.out ∧ (fillLz s z).T = s.T ∧
      (fillLz s z).Hb = s.Hb ∧ (fillLz s z).phase = s.phase := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Nonempty P.Offset] in
theorem fillLz_set (s : RState P) (z : LzCoins P) (r : Option (Flight P)) :
    fillLz { s with rOut := r } z = { fillLz s z with rOut := r } := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> rfl

omit [Nonempty P.Offset] in
theorem fillLz_input (i : Fin 2) (x : BatchInput P) (s : RState P) (z : LzCoins P) :
    rInput i x (fillLz s z) = ((rInput i x s).1, fillLz (rInput i x s).2 z) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> cases ph <;> rfl
  · simp [rInput, hi]

omit [Nonempty P.Offset] in
theorem InvD_input (i : Fin 2) (x : BatchInput P) (s : RState P) (hs : InvD s) :
    InvD (rInput i x s).2 := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases msgs <;> exact hs
  · simpa [rInput, hi] using hs

omit [Nonempty P.Offset] in
/-- Outside flight 4, the honest step commutes with `fillLz`. -/
theorem fillLz_step (s : RState P) (m : Flight P) (hs : InvD s)
    (hm : ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ) (z : LzCoins P) :
    rStep (fillLz s z) m = ((rStep s m).1, fillLz (rStep s m).2 z) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 =>
    obtain ⟨h, rfl⟩ := hs
    cases m <;> rfl
  | wait3 f1 =>
    cases m with
    | f3 ρ => exact absurd rfl (hm f1 ρ rfl)
    | _ => rfl
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6
        · simp [rStep, rSendC, rOnF5, fillLz, h6]
        · simp [rStep, rSendC, rOnF5, fillLz, h6]
    | _ => rfl
  | done f1 Δ => cases m <;> rfl

omit [Nonempty P.Offset] in
theorem InvD_step (s : RState P) (m : Flight P) (hs : InvD s) : InvD (rStep s m).2 := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => cases m <;> exact hs
  | wait3 f1 => cases m <;> exact hs
  | wait5 f1 f4 Δ =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => exact hs
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some (f4, Δ.1)) (some f5) with _ | f6
        · simp [rStep, rSendC, rOnF5, h6, InvD]
        · simp [rStep, rSendC, rOnF5, h6, InvD]
    | _ => exact hs
  | done f1 Δ => cases m <;> exact hs

omit [Nonempty P.Offset] in
/-- At flight 4, the eager tweak sender with the lazy coins `z` is the lazy rows sender `∅`. -/
theorem recF4E_setLz (e0 : P.Row → P.EncCoins) (s : RState P) (f1 : P.Flight1) (ρ : P.Seed)
    (r : P.Row → P.L) (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) :
    recF4E e0 { s with coins := setLz s.coins (r, D₀, D₁, enc) } f1 ρ =
      rPost4 s f1 ρ (lazyCoins e0 s ρ r D₀ D₁)
        (s.coins.η, D₀, D₁,
          rowsCt ∅ s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ enc) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  simp only [recF4E, rPost4, lazyCoins, Sender.packet, setLz,
    coinsAt3, ite_true]
  rfl

omit [Nonempty P.Offset] in
theorem fillLz_post4 (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) (c : SendCoins P)
    (L : P.Packet) (z : LzCoins P) : fillLz (rPost4 s f1 ρ c L).2 z = (rPost4 s f1 ρ c L).2 :=
  rfl

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

omit [Nonempty P.Table] [Nonempty { Δ // P.π Δ = 1 }] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem hsend_lazy (s : RState P) (m : Flight P) (hs : InvD s) :
    ((lzLaw encS).bind fun z =>
      (rSendWith (fun s f1 ρ => pure (recF4E (encDflt encS) s f1 ρ)) (fillLz s z) m).eval) =
      (rSendWith (lazyF4 (encDflt encS) (rowsCts encS ∅)) s m).eval.bind fun x =>
        (lzLaw encS).map fun z => (x.1, fillLz x.2 z) := by
  rcases f4_or s m with ⟨f1, ρ, hph, rfl⟩ | hm
  · have hph' : ∀ z, (fillLz s z).phase = .wait3 f1 := fun z => (lz_frame s z).2.2.2.2.trans hph
    simp only [fun z => rSendWith_f4 (fun s f1 ρ => pure (recF4E (encDflt encS) s f1 ρ))
      (fillLz s z) f1 ρ (hph' z), rSendWith_f4 _ s f1 ρ hph]
    have hfill : ∀ z, fillLz s z = { s with coins := setLz s.coins z } := by
      obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
      subst hph
      exact fun _ => rfl
    simp only [hfill, lzLaw, lazyF4, rowsCts, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
      fillLz_post4, map_fun_const, Function.comp_def, recF4E_setLz]
  · have hm' : ∀ z, ∀ f1 ρ, (fillLz s z).phase = .wait3 f1 → m ≠ .f3 ρ := fun z f1 ρ h =>
      hm f1 ρ ((lz_frame s z).2.2.2.2.symm.trans h)
    refine hsend_pure _ _ _ _ s m (rStep s m).1 (rStep s m).2 (rSendWith_step _ s m hm)
      (fun z => ?_)
    rw [rSendWith_step _ _ m (hm' z), fillLz_step s m hs hm z]

omit [Nonempty P.Table] [Nonempty { Δ // P.π Δ = 1 }] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem InvD_keep (s : RState P) (m : Flight P) (hs : InvD s) :
    ∀ x ∈ (rSendWith (lazyF4 (encDflt encS) (rowsCts encS ∅)) s m).eval.support, InvD x.2 := by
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

theorem initR_lazy :
    (initR P encS).eval = (initR P encS).eval.bind fun s => (lzLaw encS).map (fillLz s) := by
  simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg _ (funext fun T => congrArg _ (funext fun K => congrArg _ (funext fun h => ?_)))
  rw [sendCoinsS_relazy encS]
  rfl

theorem initR_InvD : ∀ s ∈ (initR P encS).eval.support, InvD s := by
  intro s hs
  simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, h, -, _, -, rfl⟩ := hs
  exact ⟨h, rfl⟩

/-- **Lazy coins** (exact): `WrecE` and the rows world `∅` give every program the same law. -/
theorem lazy_step (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (WrecE P (encDflt encS) encS).run Y ρ = (Wrows P encS ∅).run Y ρ :=
  row_run_eq _ _ InvD (lzLaw encS) fillLz (initR P encS) (initR P encS)
    (fun s z => (lz_frame s z).1) (fun s z => (lz_frame s z).2.1) fillLz_set
    (fun s z => (lz_frame s z).2.2.1) (fun s z _ => (lz_frame s z).2.2.2.1)
    (fun i x s z _ => fillLz_input i x s z) InvD_input (fun _ _ hs => hs) (hsend_lazy encS)
    (InvD_keep encS) (initR_lazy encS) (initR_InvD encS) Y ρ

variable (P) in
/-- **Record, erase, lazy** (exact): the tweak world and the rows world `∅` give every program the
same law. -/
theorem Wtw_eq_Wrows_empty (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Wtw P encS).run Y ρ = (Wrows P encS ∅).run Y ρ :=
  (Wtw_eq_Wrec P encS Y ρ).trans ((erase_step (encDflt encS) encS Y ρ).symm.trans
    (lazy_step encS Y ρ))

end Lazy

end EchoOT.BatchOTq.Receiver.Rows
