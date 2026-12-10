module

public import EchoOT.BatchOTq.Receiver.Freshness
public import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery

/-!
# The freshness assumption proved: `paperFreshnessQ` (target T-fresh)

`PaperFreshnessQ P` (`Receiver/Freshness.lean`) is eq. (4) of `mr19-one-row-qrom.tex` for the
plain oracle `ro P`. This file proves it from the generic headline
`QMachine.runState_score_le_of_outerCell` of cslib (`FreshPair/TableOracle.lean`), and derives
`TwoLevelFreshnessQ P` from it.

The instantiation:

* **The table.** The addresses are `P.Addr`, the values `P.Val`, the table `P.Table`; the rest of
  the state of `ro` is the packet hash `Hb : P.BindTable`, uniform and independent of `T`
  (`RO.init`), with `e = Equiv.refl`.
* **Table-locality of `ro`** (`handlerTableLocal`), with cost `roMainCost P + roReadCost P`:
  `mainQuery` is a local query (`isLocalKraus_xorGate_decode` for `mainFun P`), `bindQuery` a gate
  that depends only on `Hb`, `mainRead a` a read, `bindRead p` a table-free return. No port writes
  the table.
* **The target pair** of a flight 1 `f1` with `f1 i = (t, d)` (`target`): the two `H` addresses
  `(i, 0, t, d 0)` and `(i, 1, t, d 1)` the sender reads for row `i`. Their tags differ.
* **The pair score** (`pairScore`): on admissible pairs (`adm`), `z = H(i, h, t, d)` and
  `w = H(i, h + 1, t, d')`, it is `g` at the two keys the sender reconstructs,
  `key_h = t + F_h(d' + T z)` and `key_{h+1} = t + F_{h+1}(d + T w)`, at branch `h`; it is `0` off
  them. So `freshScore P g T i (some f1)` is the minimum of the pair score in the two orders
  (`freshScore_le_pairScore`).
* **The outer map** (`outer`): `o z w y = F(i, h, d' + y)`, injective in `y` and never an `H`
  address. Re-sampling `T` at `o z w (T z)` makes `key_h = t + v` uniform and moves nothing else
  (`pairScore_update`), so (H2) is the mean hypothesis of `PaperFreshnessQ` after the translation
  `x = t + v` of `P.Key` (`pairScore_resample_le`). Here `κ = |Pad|`, the size of `Val z`.

The loss of the headline is `freshLoss Q`, which is `paperL Q` (`FreshPair.freshLoss_eq`).

## Main definitions

* `FreshnessProof.adm`, `FreshnessProof.pairScore`, `FreshnessProof.outer`,
  `FreshnessProof.target`: the data of the outer-cell test for row `i`.

## Main results

* `FreshnessProof.handlerTableLocal`: `ro P` is table-local, with the costs of `PaperFreshnessQ`.
* `FreshnessProof.paperFreshnessQ`: `PaperFreshnessQ P`.
* `FreshnessProof.twoLevelFreshnessQ`: `TwoLevelFreshnessQ P`, from
  `paperL q (√ε + √(q/|Pad|))² ≤ 2 (2q + 1)⁴ (ε + 4q²/|Pad|)` (`paperL_mul_le_twoLevel`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.FreshnessProof

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Receiver.Freshness Cslib Cslib.Quantum
  Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open scoped BigOperators

variable {P : Params}

/-! ### Reading the components of an address -/

/-- The input of an `H` address (`Dom.addrH`), if the address is one. -/
def hInput : P.Addr → Option (P.Row × ZMod 2 × P.Key × P.Pad)
  | ⟨.addrH, x⟩ => some x
  | _ => none

/-- The tag of an `H` address, `0` for the other addresses. -/
def hTag (a : P.Addr) : ZMod 2 :=
  match hInput a with
  | some (_, h, _, _) => h
  | none => 0

/-- The pad of an `H` address, `0` for the other addresses. -/
def hPad (a : P.Addr) : P.Pad :=
  match hInput a with
  | some (_, _, _, d) => d
  | none => 0

/-- The tag of an `F` address (`Dom.addrF`), `0` for the other addresses. -/
def fTag : P.Addr → ZMod 2
  | ⟨.addrF, (_, h, _)⟩ => h
  | _ => 0

/-- The pad input of an `F` address, `0` for the other addresses. -/
def fPad : P.Addr → P.Pad
  | ⟨.addrF, (_, _, p)⟩ => p
  | _ => 0

theorem hInput_eq_some {a : P.Addr} {x : P.Row × ZMod 2 × P.Key × P.Pad}
    (h : hInput a = some x) : a = ⟨.addrH, x⟩ := by
  obtain ⟨d, y⟩ := a
  cases d <;> cases h
  rfl

theorem addr_ne_of_fst_ne {a b : P.Addr} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e => h (congrArg Sigma.fst e)

theorem addr_ne {d d' : Dom} {x : P.In d} {y : P.In d'} (h : d ≠ d') :
    (⟨d, x⟩ : P.Addr) ≠ ⟨d', y⟩ :=
  addr_ne_of_fst_ne h

/-! ### The data of the outer-cell test -/

/-- **The admissible pairs**: two `H` addresses of the same row and key, with opposite tags. -/
def adm (z w : P.Addr) : Prop :=
  ∃ (i : P.Row) (h : ZMod 2) (t : P.Key) (d d' : P.Pad),
    z = ⟨.addrH, (i, h, t, d)⟩ ∧ w = ⟨.addrH, (i, h + 1, t, d')⟩

/-- **The pair score**: on `z = H(i, h, t, d)` and `w = H(i, h + 1, t, d')`, the score `g` at the
keys `key_h = t + F_h(d' + T z)` and `key_{h+1} = t + F_{h+1}(d + T w)` that the sender
reconstructs, at branch `h`; `0` on every other pair. -/
noncomputable def pairScore (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ)
    (z w : P.Addr) (T : P.Table) : ℝ :=
  match hInput z, hInput w with
  | some (i, h, t, d), some (i', h', t', d') =>
      if i' = i ∧ h' = h + 1 ∧ t' = t then
        g (T.setup i) T.shared
          (fun a => if a = h then t + T.addrF i h (d' + T.addrH i h t d)
            else t + T.addrF i h' (d + T.addrH i h' t d')) h
      else 0
  | _, _ => 0

/-- **The outer map**: for `z = H(i, h, t, d)` and the value `y` of `T z`, the `F` address
`F(i, h, d' + y)` read for `key_h`, where `d'` is the pad of `w`. -/
def outer (z w : P.Addr) (y : P.Val z) : P.Addr :=
  match z, y with
  | ⟨.addrH, (i, h, _, _)⟩, y => ⟨.addrF, (i, h, hPad w + (y : P.Pad))⟩
  | z, _ => z

/-- **The target pair** of the output for row `i`: the two `H` addresses
`H(i, 0, t, d 0)` and `H(i, 1, t, d 1)` of a flight 1 with `f1 i = (t, d)`, and a fixed pair of
`H` addresses with tags `0` and `1` for `none`. -/
def target (i : P.Row) : Option P.Flight1 → P.Addr × P.Addr
  | some f1 => (⟨.addrH, (i, 0, (f1 i).1, (f1 i).2 0)⟩, ⟨.addrH, (i, 1, (f1 i).1, (f1 i).2 1)⟩)
  | none => (⟨.addrH, (i, 0, 0, 0)⟩, ⟨.addrH, (i, 1, 0, 0)⟩)

/-! ### Properties of the data -/

section Score

variable {g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ}

theorem pairScore_adm (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ)
    (T : P.Table) (i : P.Row) (h : ZMod 2) (t : P.Key) (d : P.Pad) (h' : ZMod 2) (d' : P.Pad)
    (hh : h' = h + 1) :
    pairScore g ⟨.addrH, (i, h, t, d)⟩ ⟨.addrH, (i, h', t, d')⟩ T =
      g (T.setup i) T.shared
        (fun a => if a = h then t + T.addrF i h (d' + T.addrH i h t d)
          else t + T.addrF i h' (d + T.addrH i h' t d')) h := by
  show (if i = i ∧ h' = h + 1 ∧ t = t then _ else 0) = _
  exact ite_eq_left ⟨rfl, hh, rfl⟩

theorem pairScore_nonneg (hg : ∀ A DU k h, 0 ≤ g A DU k h) (z w : P.Addr) (T : P.Table) :
    0 ≤ pairScore g z w T := by
  unfold pairScore
  split <;> (try split_ifs) <;> first | exact hg _ _ _ _ | exact le_rfl

theorem pairScore_le_one (hg : ∀ A DU k h, g A DU k h ≤ 1) (z w : P.Addr) (T : P.Table) :
    pairScore g z w T ≤ 1 := by
  unfold pairScore
  split <;> (try split_ifs) <;> first | exact hg _ _ _ _ | exact zero_le_one

theorem pairScore_of_not_adm (z w : P.Addr) (T : P.Table) (h : ¬ adm z w) :
    pairScore g z w T = 0 := by
  obtain ⟨dz, x⟩ := z
  obtain ⟨dw, y⟩ := w
  cases dz <;> cases dw <;> try rfl
  obtain ⟨i, a, t, d⟩ := x
  obtain ⟨i', a', t', d'⟩ := y
  show (if i' = i ∧ a' = a + 1 ∧ t' = t then _ else 0) = 0
  refine ite_eq_right ?_
  rintro ⟨hi, ha, ht⟩
  exact h ⟨i, a, t, d, d', rfl, by rw [hi, ha, ht]⟩

/-- The sender's key of row `i` in the two-branch form of `pairScore`, for tags `h` and
`h' = h + 1`. -/
theorem sender_key_eq (T : P.Table) (f1 : P.Flight1) (i : P.Row) {h h' : ZMod 2}
    (hh : h' = h + 1) :
    Sender.key T f1 i = fun a => if a = h then
        (f1 i).1 + T.addrF i h ((f1 i).2 h' + T.addrH i h (f1 i).1 ((f1 i).2 h))
      else (f1 i).1 + T.addrF i h' ((f1 i).2 h + T.addrH i h' (f1 i).1 ((f1 i).2 h')) := by
  subst hh
  have hne : ∀ a h : ZMod 2, ¬ a = h → a = h + 1 := by decide
  have h2 : ∀ h : ZMod 2, h + 1 + 1 = h := by decide
  funext a
  split_ifs with ha
  · subst ha
    rfl
  · obtain rfl := hne a h ha
    simp only [Sender.key, Params.openKey, h2]

/-- **The fresh score is below the pair score of the target, in both orders.** -/
theorem freshScore_le_pairScore (hg : ∀ A DU k h, 0 ≤ g A DU k h) (i : P.Row)
    (b : Option P.Flight1) (T : P.Table) :
    freshScore P g T i b ≤ pairScore g (target i b).1 (target i b).2 T ∧
      freshScore P g T i b ≤ pairScore g (target i b).2 (target i b).1 T := by
  cases b with
  | none => exact ⟨pairScore_nonneg hg _ _ _, pairScore_nonneg hg _ _ _⟩
  | some f1 =>
    have e01 : (1 : ZMod 2) = 0 + 1 := by decide
    have e10 : (0 : ZMod 2) = 1 + 1 := by decide
    constructor
    · change min _ _ ≤ pairScore g ⟨.addrH, (i, 0, (f1 i).1, (f1 i).2 0)⟩
        ⟨.addrH, (i, 1, (f1 i).1, (f1 i).2 1)⟩ T
      rw [pairScore_adm g T i 0 _ _ 1 _ e01, ← sender_key_eq T f1 i e01]
      exact min_le_left _ _
    · change min _ _ ≤ pairScore g ⟨.addrH, (i, 1, (f1 i).1, (f1 i).2 1)⟩
        ⟨.addrH, (i, 0, (f1 i).1, (f1 i).2 0)⟩ T
      rw [pairScore_adm g T i 1 _ _ 0 _ e10, ← sender_key_eq T f1 i e10]
      exact min_le_right _ _

theorem target_ne (i : P.Row) (b : Option P.Flight1) : (target i b).1 ≠ (target i b).2 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  cases b <;> exact fun e => h01 (congrArg hTag e)

theorem outer_injective (z w : P.Addr) (h : adm z w) : Function.Injective (outer z w) := by
  obtain ⟨i, a, t, d, d', rfl, rfl⟩ := h
  intro y₁ y₂ hy
  exact add_left_cancel (congrArg fPad hy)

theorem outer_ne (z w : P.Addr) (h : adm z w) (y : P.Val z) : outer z w y ≠ z := by
  obtain ⟨i, a, t, d, d', rfl, rfl⟩ := h
  exact addr_ne_of_fst_ne (show Dom.addrF ≠ Dom.addrH by decide)

/-- **Re-sampling the outer cell** sets `key_h` to `t + v` and moves nothing else. -/
theorem pairScore_update (T : P.Table) (i : P.Row) (h : ZMod 2) (t : P.Key) (d d' : P.Pad)
    (v : P.Key) :
    pairScore g ⟨.addrH, (i, h, t, d)⟩ ⟨.addrH, (i, h + 1, t, d')⟩
        (Function.update T (⟨.addrF, (i, h, d' + T.addrH i h t d)⟩ : P.Addr) v) =
      g (T.setup i) T.shared
        (fun a => if a = h then t + v
          else t + T.addrF i (h + 1) (d + T.addrH i (h + 1) t d')) h := by
  have hh : h + 1 ≠ h := by revert h; decide
  set T' : P.Table := Function.update T (⟨.addrF, (i, h, d' + T.addrH i h t d)⟩ : P.Addr) v
    with hT'
  have e1 : T'.setup i = T.setup i :=
    Function.update_of_ne (addr_ne (show Dom.setupRow ≠ Dom.addrF by decide)) _ _
  have e2 : T'.shared = T.shared :=
    Function.update_of_ne (addr_ne (show Dom.setupShared ≠ Dom.addrF by decide)) _ _
  have e3 : ∀ h t d, T'.addrH i h t d = T.addrH i h t d := fun _ _ _ =>
    Function.update_of_ne (addr_ne (show Dom.addrH ≠ Dom.addrF by decide)) _ _
  have e4 : T'.addrF i h (d' + T.addrH i h t d) = v := Function.update_self _ _ _
  have e5 : ∀ p, T'.addrF i (h + 1) p = T.addrF i (h + 1) p := fun p =>
    Function.update_of_ne (by intro e; exact hh (congrArg fTag e)) _ _
  rw [pairScore_adm g T' i h t d (h + 1) d' rfl, e1, e2, e3, e3, e4, e5]

/-- **(H2)**: re-sampling the outer cell makes the pair score at most `ε` on average. -/
theorem pairScore_resample_le {ε : ℝ}
    (hε : ∀ A DU (h : ZMod 2) (k : P.Key),
      𝔼 x : P.Key, g A DU (fun a => if a = h then x else k) h ≤ ε)
    (z w : P.Addr) (hzw : adm z w) (T : P.Table) :
    (Fintype.card (P.Val (outer z w (T z))) : ℝ)⁻¹ *
      ∑ v : P.Val (outer z w (T z)), pairScore g z w (Function.update T (outer z w (T z)) v) ≤
      ε := by
  obtain ⟨i, h, t, d, d', rfl, rfl⟩ := hzw
  have hcard : Fintype.card (P.Val (outer ⟨.addrH, (i, h, t, d)⟩ ⟨.addrH, (i, h + 1, t, d')⟩
      (T ⟨.addrH, (i, h, t, d)⟩))) = Fintype.card P.Key :=
    Fintype.card_congr (Equiv.refl _)
  have hsum : ∑ v : P.Val (outer ⟨.addrH, (i, h, t, d)⟩ ⟨.addrH, (i, h + 1, t, d')⟩
      (T ⟨.addrH, (i, h, t, d)⟩)), pairScore g ⟨.addrH, (i, h, t, d)⟩
        ⟨.addrH, (i, h + 1, t, d')⟩ (Function.update T (outer ⟨.addrH, (i, h, t, d)⟩
          ⟨.addrH, (i, h + 1, t, d')⟩ (T ⟨.addrH, (i, h, t, d)⟩)) v) =
      ∑ v : P.Key, pairScore g ⟨.addrH, (i, h, t, d)⟩ ⟨.addrH, (i, h + 1, t, d')⟩
        (Function.update T (⟨.addrF, (i, h, d' + T.addrH i h t d)⟩ : P.Addr) v) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  rw [hcard, hsum]
  simp only [pairScore_update]
  set k := t + T.addrF i (h + 1) (d + T.addrH i (h + 1) t d')
  have htr : ∑ v : P.Key, g (T.setup i) T.shared (fun a => if a = h then t + v else k) h =
      ∑ x : P.Key, g (T.setup i) T.shared (fun a => if a = h then x else k) h :=
    Fintype.sum_equiv (Equiv.addLeft t) _ _ fun _ => rfl
  rw [htr, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card]
  exact hε _ _ h k

end Score

/-! ### `ro` is table-local -/

/-- The cost on the ports of `ro` of `PaperFreshnessQ`: coherent main-table queries and classical
reads. -/
def roCost (P : Params) (p : RO.Port P) : ℕ := roMainCost P p + roReadCost P p

/-- The main-table query is a local Kraus family, with the address projectors of the decoder. -/
theorem isLocalKraus_mainFun (P : Params) :
    IsLocalKraus (fun (_ : Unit) (T : Table P.Val) =>
      (xorGate (mainFun P T) : Matrix (Fin (bits P.Addr + P.w) → Bool) _ ℂ))
      (addrProj (b := P.w) (decode P.Addr)) :=
  isLocalKraus_xorGate_decode (decode P.Addr) (fun a v => bitVecEquiv P.w (P.enc a.1 v))
    (fun _ _ => false) (mainFun P) fun T s => by
      unfold mainFun
      cases decode P.Addr s <;> rfl

/-- **`ro` is table-local**: its state is the main table and the packet hash, drawn uniformly and
independently, and each port is a local query, a gate of the packet hash, a read or a return, with
cost `roCost`. -/
theorem handlerTableLocal (P : Params) [Nonempty P.Table] [∀ a, Nonempty (P.Val a)] :
    (ro P).HandlerTableLocal (X := P.Addr) (Val := P.Val) P.BindTable (Equiv.refl _)
      (Cslib.Probability.PMF.uniformOfFintype P.BindTable) (roCost P) where
  init := by
    change (do
      let T ← ProbComp.uniform P.Table
      let Hb ← ProbComp.uniform P.BindTable
      return (T, Hb) : ProbComp (RO.State P)).eval = _
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    congr 1
  handle := by
    rintro (_ | _ | a | p) r
    · exact .query (q := 0) Function.Embedding.inr (fun T => xorGate (mainFun P T))
        (addrProj (b := P.w) (decode P.Addr)) (isLocalKraus_mainFun P)
        (fun T _ => pure ((), (T, r))) (.ret (fun T => ((), (T, r))) ⟨(), r, fun _ => rfl⟩)
    · exact .same Function.Embedding.inr (xorGate (bindFun P r)) (fun T _ => pure ((), (T, r)))
        (.ret (fun T => ((), (T, r))) ⟨(), r, fun _ => rfl⟩)
    · exact .read (q := 0) a (fun v T => pure (v, (T, r)))
        fun v => .ret (fun T => (v, (T, r))) ⟨v, r, fun _ => rfl⟩
    · exact .ret (fun T => (r p, (T, r))) ⟨r p, r, fun _ => rfl⟩

/-- The two budgets of `PaperFreshnessQ` are one budget for `roCost`. -/
theorem isCostBounded_roCost {WZ : Type} {α : Type}
    {Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) α} {q : ℕ}
    (hread : OracleComp.IsCostBounded (portCost (roReadCost P)) Y 0)
    (hmain : OracleComp.IsCostBounded (portCost (roMainCost P)) Y q) :
    OracleComp.IsCostBounded (portCost (roCost P)) Y q := by
  have h := hmain.add hread
  rw [add_zero] at h
  refine (congrArg (fun c => OracleComp.IsCostBounded c Y q) ?_).mpr h
  funext x
  rcases x with _ | _ | ⟨_, _⟩ <;> rfl

/-! ### The theorems -/

/-- **`PaperFreshnessQ` holds**: eq. (4) for `ro`, from the outer-cell headline of cslib. -/
theorem paperFreshnessQ (P : Params) [Nonempty P.Table] : PaperFreshnessQ P := by
  intro WZ _ Ref _ _ Y q hread hmain ρ i g ε hg0 hg1 hε
  have : ∀ a, Nonempty (P.Val a) := fun a => ⟨Classical.arbitrary P.Table a⟩
  let : Fintype (ro P).State := inferInstanceAs (Fintype (RO.State P))
  have hL : paperL q = freshLoss q := by rw [freshLoss_eq]; rfl
  rw [hL]
  exact QMachine.runState_score_le_of_outerCell (handlerTableLocal P)
    (isCostBounded_roCost hread hmain) ρ (target i) (fun b T => freshScore P g T i b) adm outer
    (pairScore g) ε (Fintype.card P.Pad) (target_ne i)
    (fun b T => freshScore_nonneg P hg0 T i b) (fun b T => freshScore_le_pairScore hg0 i b T)
    (pairScore_nonneg hg0) (pairScore_le_one hg1) Fintype.card_pos
    (fun z w T h => pairScore_of_not_adm z w T h) outer_injective outer_ne
    (pairScore_resample_le hε)
    fun z w h => by
      obtain ⟨i, a, t, d, d', rfl, rfl⟩ := h
      exact (Fintype.card_congr (Equiv.refl P.Pad)).le

/-- `paperL q (√ε + √(q/c))² ≤ 2 (2q + 1)⁴ (ε + 4q²/c)`. -/
theorem paperL_mul_le_twoLevel (q : ℕ) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    paperL q * (√ε + √((q : ℝ) / c)) ^ 2 ≤ 2 * (2 * (q : ℝ) + 1) ^ 4 * (ε + 4 * (q : ℝ) ^ 2 / c) :=
        by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hb : 0 ≤ (q : ℝ) / c := div_nonneg hq0 hc.le
  have h1 : (√ε + √((q : ℝ) / c)) ^ 2 ≤ 2 * (ε + (q : ℝ) / c) := by
    nlinarith [sq_nonneg (√ε - √((q : ℝ) / c)), Real.sq_sqrt hε, Real.sq_sqrt hb]
  have h2 : 0 ≤ paperL q ∧ paperL q ≤ (2 * (q : ℝ) + 1) ^ 4 := by
    unfold paperL
    split_ifs with hq
    · subst hq
      norm_num
    · have h1q : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      have hdiff : (2 * (q : ℝ) + 1) ^ 4 - (4 * (q : ℝ) - 2) * (1 + (q : ℝ) * ((q : ℝ) - 1)) =
          16 * (q : ℝ) ^ 4 + 28 * (q : ℝ) ^ 3 + 30 * (q : ℝ) ^ 2 + 2 * q + 3 := by ring
      constructor
      · exact mul_nonneg (by linarith) (by nlinarith)
      · nlinarith [pow_nonneg hq0 4, pow_nonneg hq0 3, pow_nonneg hq0 2]
  have h3 : (q : ℝ) / c ≤ 4 * (q : ℝ) ^ 2 / c := by
    refine div_le_div_of_nonneg_right ?_ hc.le
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      norm_num
    · have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
  calc paperL q * (√ε + √((q : ℝ) / c)) ^ 2
      ≤ (2 * (q : ℝ) + 1) ^ 4 * (2 * (ε + (q : ℝ) / c)) :=
        mul_le_mul h2.2 h1 (sq_nonneg _) (by positivity)
    _ ≤ (2 * (q : ℝ) + 1) ^ 4 * (2 * (ε + 4 * (q : ℝ) ^ 2 / c)) := by gcongr
    _ = 2 * (2 * (q : ℝ) + 1) ^ 4 * (ε + 4 * (q : ℝ) ^ 2 / c) := by ring

/-- **`TwoLevelFreshnessQ` holds**, from `paperFreshnessQ` and `paperL_mul_le_twoLevel`. -/
theorem twoLevelFreshnessQ (P : Params) [Nonempty P.Table] : TwoLevelFreshnessQ P := by
  intro WZ _ Ref _ _ Y q hread hmain ρ i g ε hg0 hg1 hε
  have hε0 : 0 ≤ ε := by
    obtain ⟨T⟩ := ‹Nonempty P.Table›
    exact le_trans (Finset.expect_nonneg fun x _ => hg0 _ _ _ _) (hε (T.setup i) T.shared 0 0)
  exact (paperFreshnessQ P WZ Ref Y q hread hmain ρ i g ε hg0 hg1 hε).trans
    (paperL_mul_le_twoLevel q hε0 (by exact_mod_cast Fintype.card_pos))

end EchoOT.BatchOTq.Receiver.FreshnessProof
