module

public import QromOT.Security.Passive.Tails.Prob
public import CslibFrontier.Crypto.Protocols.UC.Quantum.InitLaw

/-!
# Step 3 of the passive chain: both tails of every row replaced

`PCfg.tails P R` replaces both tails of the rows of `R` in the packet of flight 4 by the uniform
tails `tl i 0`, `tl i 1` (`hideTails`). `PCfg.h2 = tails ∅` and `PCfg.h3 = tails univ`.

## One row (`step3_row`)

For `i ∉ R`, `tails R` and `tails (insert i R)` differ only in row `i` of the packet. Their initial
laws are within `2 τ` (`tails_close`), and G4 (`abs_sub_run_withInit_le_of_closeTo`) carries this to
every run.

* The initial law, unfolded (`eagerOf_tails`): a chain of independent draws, of which the hybrid
  reads `T₀`, `Hb`, `n`, `b`, `K`, `ρ`, `ab`, the sender's coins and `tl`.
* The encryption coin of row `i` (`samplePi_resample`) and the tails of row `i`
  (`uniform_resample`) are drawn again next to each other (`inner_close`), so the law is a common
  continuation of the ciphertext of row `i`, honest or with both tails replaced.
* Both tails (`two_tails_close`), in the order of audit N6: `ct → replaceTail 0 ct v0`
  (`closeTo_replace` at branch `0`), then branch `1` under the common continuation
  `replaceTail 0 · v0` (`closeTo_replace` at branch `1`, `CloseTo.bind_left`). This is
  `dist₀ + dist₁` at the keys `Sender.key T f1 i = K i` (`key_programFirst`) and the offsets.
* Averaged over the uniform keys `K` and the offsets `D₀`, `D₁` (`closeTo_bind_unif`), this is at
  most `2 τ` (`mean_tb_le`, from `mean_two_le`: `RowHiding.mean_sq` averages over the key **and**
  the offset of branch `h`, and Jensen).

No freshness is needed (audit A1): the encryption coins and the tails are fresh draws, not read
from the oracle; the bound holds for every table, jointly with it.

## The telescope (`step3_tele`, `step3P`)

`|Pr_{tails ∅} − Pr_{tails s}| ≤ |s| · 2 τ` by induction on `s`; at `s = univ`:
`|Pr_h2 − Pr_h3| ≤ |Row| · 2 τ`.

## Main results

* `two_tails_close`, `inner_close`, `tails_close`, `step3_row`, `step3_tele`.
* `step3P`: `|Pr_h2 − Pr_h3| ≤ |Row| · (2 τ)` for every program `Y` on the world interface.
* `step3P_exec`: the same with the adversary in front, in `PassiveCase`'s form.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Tails

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOTq.Passive Cslib
  Cslib.Probability Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open scoped BigOperators ENNReal

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params}

/-! ### The initial law of `tails R` -/

/-- The prescribed table of the hybrids with uniform keys: flight 1's four address cells of every
row prescribed, with the keys `K`. -/
def progT (T₀ : P.Table) (n : FirstNonce P) (K : P.Row → ZMod 2 → P.Key) : P.Table :=
  programFirst T₀ (firstFlight n) (firstPads n) K

/-- The state of `tails R` with the packet `L`. -/
def tailSt (T : P.Table) (Hb : P.BindTable) (f1 : P.Flight1) (b : P.Row → ZMod 2) (ρ : P.Seed)
    (ab : P.OutSeed) (sc : SendCoins P) (L : P.Packet) : PSt P :=
  PSt.start ⟨T, Hb, f1, L, Hb L, ρ, Sender.tags T sc ρ, true, ab, sc.ζ, none⟩
    (some (labCorr ab (trueLabels sc b (Sender.delta T sc ρ)))) (some (tablePad T sc ρ ab))

/-- **The state of `tails R`**: it reads the packet `tailPacket … R`, and of the draws only `T₀`,
`Hb`, `n`, `b`, `K`, `ρ`, `ab`, the sender's coins and the tails. -/
theorem eagerOf_tails (H : RowHiding P) (R : Finset P.Row) (d : Draws P H) :
    eagerOf H (PCfg.tails P R) d =
      tailSt (progT d.T₀ d.n d.K) d.Hb (firstFlight d.n) d.b d.ρ d.ab d.sc
        (tailPacket H R (progT d.T₀ d.n d.K) d.sc (firstFlight d.n) (honestLabels d.sc) d.tl) :=
  rfl

/-! ### The rows of the packet -/

section Rows

variable (H : RowHiding P)

/-- The rows of `tailPacket`. -/
def rowsOf (R : Finset P.Row) (T : P.Table) (s : SendCoins P) (f1 : P.Flight1)
    (μ : P.Row → ZMod 2 → P.L) (tl : P.Row → ZMod 2 → H.Tail) : P.Row → P.RowCt :=
  (tailPacket H R T s f1 μ tl).2.2.2

variable {H}

/-- Row `i ∉ R` of `tailPacket … R`, with its encryption coin set to `x`. -/
theorem rows_R {R : Finset P.Row} {i : P.Row} (hi : i ∉ R) (T : P.Table) (r : P.Row → P.L)
    (Δ₀ : {Δ : P.L // P.π Δ = 1}) (η : P.Salt) (D₀ D₁ : P.Offset) (e : P.Row → P.EncCoins)
    (ζ : P.OutSalt) (x : P.EncCoins) (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L)
    (tl : P.Row → ZMod 2 → H.Tail) :
    tailPacket H R T ⟨r, Δ₀, η, D₀, D₁, Function.update e i x, ζ⟩ f1 μ tl =
      (η, D₀, D₁, Function.update (rowsOf H R T ⟨r, Δ₀, η, D₀, D₁, e, ζ⟩ f1 μ tl) i
        (P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (μ i) (P.offset D₀ D₁) x)) := by
  simp only [tailPacket, rowsOf, Prod.mk.injEq, true_and]
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

/-- Row `i` of `tailPacket … (insert i R)`, with its encryption coin set to `x`. -/
theorem rows_ins {R : Finset P.Row} {i : P.Row} (T : P.Table) (r : P.Row → P.L)
    (Δ₀ : {Δ : P.L // P.π Δ = 1}) (η : P.Salt) (D₀ D₁ : P.Offset) (e : P.Row → P.EncCoins)
    (ζ : P.OutSalt) (x : P.EncCoins) (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L)
    (tl : P.Row → ZMod 2 → H.Tail) :
    tailPacket H (insert i R) T ⟨r, Δ₀, η, D₀, D₁, Function.update e i x, ζ⟩ f1 μ tl =
      (η, D₀, D₁, Function.update (rowsOf H R T ⟨r, Δ₀, η, D₀, D₁, e, ζ⟩ f1 μ tl) i
        (hideTails H (P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (μ i) (P.offset D₀ D₁) x)
          (tl i 0) (tl i 1))) := by
  simp only [tailPacket, rowsOf, Prod.mk.injEq, true_and]
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The rows other than `i` do not read the tails of row `i`. -/
theorem rows_update_tl (R : Finset P.Row) (i : P.Row) (T : P.Table) (s : SendCoins P)
    (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L) (tl : P.Row → ZMod 2 → H.Tail)
    (w : ZMod 2 → H.Tail) (c : P.RowCt) :
    Function.update (rowsOf H R T s f1 μ (Function.update tl i w)) i c =
      Function.update (rowsOf H R T s f1 μ tl) i c := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [rowsOf, tailPacket, hj]

end Rows

/-! ### One row, both tails -/

section Close

variable (encS : ProbComp P.EncCoins) (H : RowHiding P)

/-- The two distances of row `i` of the table `T` at offsets `D₀, D₁`. -/
noncomputable def tb (T : P.Table) (f1 : P.Flight1) (i : P.Row) (D₀ D₁ : P.Offset) : ℝ :=
  H.dist (T.setup i) T.shared (Sender.key T f1 i) (P.offset D₀ D₁) 0 +
    H.dist (T.setup i) T.shared (Sender.key T f1 i) (P.offset D₀ D₁) 1

theorem tb_nonneg (T : P.Table) (f1 : P.Flight1) (i : P.Row) (D₀ D₁ : P.Offset) :
    0 ≤ tb H T f1 i D₀ D₁ :=
  add_nonneg (H.dist_nonneg _ _ _ _ _) (H.dist_nonneg _ _ _ _ _)

/-- **Both tails of one row ciphertext**, as a statistical distance: replacing both tails by
independent uniform tails costs `dist₀ + dist₁`. The order is audit N6's: branch `0` directly,
then branch `1` under the common continuation `replaceTail 0 · v0`. -/
theorem two_tails_close (hS : encS.eval = P.encLaw) (A : P.RowPub) (DU : P.SharedPub)
    (k : ZMod 2 → P.Key) (μ : ZMod 2 → P.L) (D : ZMod 2 → P.Offset) :
    CloseTo (encS.eval.map (P.encrypt A DU k μ D))
      (encS.eval.bind fun e => (𝒰 (ZMod 2 → H.Tail)).map fun w =>
        hideTails H (P.encrypt A DU k μ D e) (w 0) (w 1))
      (ENNReal.ofReal (H.dist A DU k D 0 + H.dist A DU k D 1)) := by
  have h0 := Receiver.Rows.closeTo_replace H encS hS A DU k μ D 0
  have h1 := (Receiver.Rows.closeTo_replace H encS hS A DU k μ D 1).bind_left
    (fun x => (𝒰 H.Tail).map (H.replaceTail 0 x))
  have e1 : (encS.eval.map (P.encrypt A DU k μ D)).bind
      (fun x => (𝒰 H.Tail).map (H.replaceTail 0 x)) =
      encS.eval.bind fun e => (𝒰 H.Tail).map (H.replaceTail 0 (P.encrypt A DU k μ D e)) :=
    PMF.bind_map _ _ _
  have e2 : (encS.eval.bind fun e => (𝒰 H.Tail).map (H.replaceTail 1 (P.encrypt A DU k μ D e))).bind
      (fun x => (𝒰 H.Tail).map (H.replaceTail 0 x)) =
      encS.eval.bind fun e => (𝒰 (ZMod 2 → H.Tail)).map fun w =>
        hideTails H (P.encrypt A DU k μ D e) (w 0) (w 1) := by
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [PMF.bind_map, uniform_pair]
    rfl
  rw [e1, e2] at h1
  rw [ENNReal.ofReal_add (H.dist_nonneg _ _ _ _ _) (H.dist_nonneg _ _ _ _ _)]
  exact h0.trans h1

/-- **The draws after the offsets, for one row.** With every draw before the encryption coins
fixed, the laws of `tails R` and `tails (insert i R)` (any final map `Ψ` that does not read the
encryption coins) are within the two distances of row `i`: the coin of row `i` and the tails of
row `i` are drawn again next to each other, and the rest is a common continuation of the
ciphertext of row `i`. -/
theorem inner_close [Nonempty P.OutSalt] (hS : encS.eval = P.encLaw) (R : Finset P.Row)
    (i : P.Row) (hi : i ∉ R)
    (T : P.Table) (f1 : P.Flight1) (r : P.Row → P.L) (Δ₀ : {Δ : P.L // P.π Δ = 1}) (η : P.Salt)
    (D₀ D₁ : P.Offset) {β : Type} (Ψ : (P.Row → P.EncCoins) → P.OutSalt → P.Packet → β)
    (hΨ : ∀ enc enc' ζ L, Ψ enc ζ L = Ψ enc' ζ L) :
    CloseTo
      ((samplePi encS).eval.bind fun enc => (𝒰 P.OutSalt).bind fun ζ =>
        (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => PMF.pure (Ψ enc ζ
          (tailPacket H R T ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩ f1 (fun i a => r i + a • Δ₀.1) tl)))
      ((samplePi encS).eval.bind fun enc => (𝒰 P.OutSalt).bind fun ζ =>
        (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => PMF.pure (Ψ enc ζ
          (tailPacket H (insert i R) T ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩ f1
            (fun i a => r i + a • Δ₀.1) tl)))
      (ENNReal.ofReal (tb H T f1 i D₀ D₁)) := by
  set μ : P.Row → ZMod 2 → P.L := fun i a => r i + a • Δ₀.1 with hμ
  conv => arg 1; rw [Receiver.Rows.samplePi_resample encS i]
  conv => arg 2; rw [Receiver.Rows.samplePi_resample encS i]
  refine CloseTo.bind_right _ fun enc _ => ?_
  let ct : P.EncCoins → P.RowCt :=
    P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (μ i) (P.offset D₀ D₁)
  let Φ : P.OutSalt → (P.Row → ZMod 2 → H.Tail) → P.RowCt → β := fun ζ tl x =>
    Ψ enc ζ (η, D₀, D₁, Function.update (rowsOf H R T ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩ f1 μ tl) i x)
  let Kont : P.RowCt → PMF β := fun x =>
    (𝒰 P.OutSalt).bind fun ζ => (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => PMF.pure (Φ ζ tl x)
  have hL : (encS.eval.bind fun e => (𝒰 P.OutSalt).bind fun ζ =>
      (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => PMF.pure (Ψ (Function.update enc i e) ζ
        (tailPacket H R T ⟨r, Δ₀, η, D₀, D₁, Function.update enc i e, ζ⟩ f1 μ tl))) =
      (encS.eval.map ct).bind Kont := by
    rw [PMF.bind_map]
    refine congrArg _ (funext fun e => ?_)
    refine congrArg _ (funext fun ζ => congrArg _ (funext fun tl => ?_))
    rw [rows_R hi, hΨ (Function.update enc i e) enc]
  have hR : (encS.eval.bind fun e => (𝒰 P.OutSalt).bind fun ζ =>
      (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => PMF.pure (Ψ (Function.update enc i e) ζ
        (tailPacket H (insert i R) T ⟨r, Δ₀, η, D₀, D₁, Function.update enc i e, ζ⟩ f1 μ tl))) =
      (encS.eval.bind fun e => (𝒰 (ZMod 2 → H.Tail)).map fun w =>
        hideTails H (ct e) (w 0) (w 1)).bind Kont := by
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [PMF.bind_map]
    calc ((𝒰 P.OutSalt).bind fun ζ => (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl =>
          PMF.pure (Ψ (Function.update enc i e) ζ
            (tailPacket H (insert i R) T ⟨r, Δ₀, η, D₀, D₁, Function.update enc i e, ζ⟩ f1 μ tl)))
        = (𝒰 P.OutSalt).bind fun ζ => (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl =>
            PMF.pure (Φ ζ tl (hideTails H (ct e) (tl i 0) (tl i 1))) := by
          refine congrArg _ (funext fun ζ => congrArg _ (funext fun tl => ?_))
          rw [rows_ins, hΨ (Function.update enc i e) enc]
      _ = (𝒰 P.OutSalt).bind fun ζ => (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl =>
            (𝒰 (ZMod 2 → H.Tail)).bind fun w => PMF.pure (Φ ζ tl (hideTails H (ct e) (w 0) (w 1)))
                := by
          refine congrArg _ (funext fun ζ => ?_)
          rw [uniform_resample i]
          refine congrArg _ (funext fun tl => congrArg _ (funext fun w => ?_))
          simp only [Function.update_self, Φ, rows_update_tl]
      _ = (𝒰 (ZMod 2 → H.Tail)).bind fun w => (𝒰 P.OutSalt).bind fun ζ =>
            (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl =>
              PMF.pure (Φ ζ tl (hideTails H (ct e) (w 0) (w 1))) := by
          exact (congrArg (PMF.bind _) (funext fun ζ => PMF.bind_comm _ _ _)).trans
            (PMF.bind_comm _ _ _)
  rw [hL, hR]
  exact (two_tails_close encS H hS _ _ _ _ _).bind_left Kont

/-- **The mean of the two distances over the keys and the offsets** is at most `2 τ`: the keys
of the prescribed table are the uniform `K i` (`key_programFirst`), and `mean_two_le`. -/
theorem mean_tb_le (hpad : ∀ x : P.Pad, x + x = 0) (T₀ : P.Table) (n : FirstNonce P)
    (i : P.Row) :
    𝔼 K : P.Row → ZMod 2 → P.Key, 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
      tb H (progT T₀ n K) (firstFlight n) i D₀ D₁ ≤ 2 * H.τ := by
  have hk : ∀ K, Sender.key (progT T₀ n K) (firstFlight n) i = K i := fun K =>
    funext fun a => key_programFirst T₀ (firstFlight n) (firstPads n) K hpad i a
  simp only [tb, hk]
  exact mean_two_le H (T₀.setup i) T₀.shared i

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (keyS : ProbComp P.KeyCoins)

/-- **One row, the initial laws**: `tails R` and `tails (insert i R)` have initial laws within
`2 τ`. -/
theorem tails_close (hS : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0)
    (R : Finset P.Row) (i : P.Row) (hi : i ∉ R) :
    CloseTo (init₀ P encS keyS H (PCfg.tails P R)).eval
      (init₀ P encS keyS H (PCfg.tails P (insert i R))).eval (ENNReal.ofReal (2 * H.τ)) := by
  rw [init₀_eval, init₀_eval]
  simp only [drawAll, sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, eagerOf_tails, PMF.bind_const]
  refine CloseTo.bind_right _ fun T₀ _ => ?_
  refine CloseTo.bind_right _ fun Hb _ => ?_
  refine CloseTo.bind_right _ fun n _ => ?_
  refine CloseTo.bind_right _ fun b _ => ?_
  refine (Receiver.Rows.closeTo_bind_unif
    (fun K => 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset, tb H (progT T₀ n K) (firstFlight n) i D₀ D₁)
    (fun K => Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => tb_nonneg H _ _ _ _ _)
    fun K => ?_).mono (ENNReal.ofReal_le_ofReal (mean_tb_le H hpad T₀ n i))
  refine CloseTo.bind_right _ fun ρ _ => ?_
  refine CloseTo.bind_right _ fun ab _ => ?_
  refine CloseTo.bind_right _ fun r _ => ?_
  refine CloseTo.bind_right _ fun Δ₀ _ => ?_
  refine CloseTo.bind_right _ fun η _ => ?_
  refine Receiver.Rows.closeTo_bind_unif
    (fun D₀ => 𝔼 D₁ : P.Offset, tb H (progT T₀ n K) (firstFlight n) i D₀ D₁)
    (fun D₀ => Finset.expect_nonneg fun _ _ => tb_nonneg H _ _ _ _ _) fun D₀ => ?_
  refine Receiver.Rows.closeTo_bind_unif
    (fun D₁ => tb H (progT T₀ n K) (firstFlight n) i D₀ D₁)
    (fun D₁ => tb_nonneg H _ _ _ _ _) fun D₁ => ?_
  exact inner_close encS H hS R i hi (progT T₀ n K) (firstFlight n) r Δ₀ η D₀ D₁
    (fun enc ζ L => tailSt (progT T₀ n K) Hb (firstFlight n) b ρ ab ⟨r, Δ₀, η, D₀, D₁, enc, ζ⟩ L)
    (fun _ _ _ _ => rfl)

end Close

/-! ### The machines -/

section Machines

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 3, one row**: replacing both tails of a row `i ∉ R` moves the probability of every event
by at most `2 τ`, for every program on the world interface. -/
theorem step3_row (hS : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0)
    (R : Finset P.Row) (i : P.Row) (hi : i ∉ R)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((POuter P encS keyS H (PCfg.tails P R)).run Y ρ).toOuterMeasure S).toReal -
        (((POuter P encS keyS H (PCfg.tails P (insert i R))).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * H.τ :=
  QMachine.abs_sub_run_withInit_le_of_closeTo (POuter₀ P encS keyS H)
    (init₀ P encS keyS H (PCfg.tails P R)) (init₀ P encS keyS H (PCfg.tails P (insert i R)))
    (by linarith [H.τ_nonneg]) (tails_close encS H keyS hS hpad R i hi) Y ρ S

/-- **The telescope**: `tails ∅` and `tails s` are within `|s| · 2 τ`. -/
theorem step3_tele (hS : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (s : Finset P.Row) :
    |(((POuter P encS keyS H (PCfg.tails P ∅)).run Y ρ).toOuterMeasure S).toReal -
        (((POuter P encS keyS H (PCfg.tails P s)).run Y ρ).toOuterMeasure S).toReal| ≤
      s.card * (2 * H.τ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih (step3_row encS keyS H hS hpad s a ha Y ρ S))

/-- **Step 3**: the hybrids `h2` (`tails ∅`) and `h3` (`tails univ`) put probabilities within
`|Row| · (2 τ)` on every event, for every program on the world interface. -/
theorem step3P (hS : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((POuter P encS keyS H (PCfg.h2 P)).run Y ρ).toOuterMeasure S).toReal -
        (((POuter P encS keyS H (PCfg.h3 P)).run Y ρ).toOuterMeasure S).toReal| ≤
      Fintype.card P.Row * (2 * H.τ) := by
  have h := step3_tele encS keyS H hS hpad Y ρ S Finset.univ
  rw [Finset.card_univ] at h
  exact h

/-- **Step 3, with the adversary in front**, in the form of `PassiveCase`. -/
theorem step3P_exec (hS : encS.eval = P.encLaw) (hpad : ∀ x : P.Pad, x + x = 0)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set β) :
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h2 P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h3 P))).run Z ρ).toOuterMeasure S).toReal| ≤
      Fintype.card P.Row * (2 * H.τ) := by
  rw [QMachine.run_comp ((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      (POuter P encS keyS H (PCfg.h2 P)) Z ρ,
    QMachine.run_comp ((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      (POuter P encS keyS H (PCfg.h3 P)) Z ρ]
  exact step3P encS keyS H hS hpad _ _ S

end Machines

end QromOT.BatchOTq.Passive.Tails
